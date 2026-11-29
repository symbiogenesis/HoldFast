-- SPDX-License-Identifier: Apache-2.0
local case = vim.json.decode(table.concat(vim.fn.readfile(vim.env.HOLDFAST_DAP_CASE), "\n"))
vim.opt.runtimepath:prepend(case.plugin)
local dap = require("dap")
local key = "holdfast-qualification"
local observed = {stops = {}}
local stop, exited
dap.listeners.after.event_stopped[key] = function(_, body)
  stop = body
  table.insert(observed.stops, body.reason)
end
dap.listeners.after.event_exited[key] = function(_, body)
  exited = body.exitCode
end
local function wait(predicate, label)
  assert(vim.wait(15000, predicate, 10), "waiting for " .. label)
end
local function frame_at(line)
  local frame
  wait(function()
    local session = dap.session()
    frame = session and session.current_frame
    return frame and frame.line == line and frame.scopes
  end, "frame and scopes at line " .. line)
  assert(frame.source.path == case.launch.source, vim.inspect(frame.source))
  assert(vim.api.nvim_buf_get_name(0) == frame.source.path)
  assert(vim.api.nvim_win_get_cursor(0)[1] == line)
  return frame
end
local function request(method, params, failure)
  local done, err, body
  assert(dap.session()):request(method, params, function(e, result)
    err, body, done = e, result, true
  end)
  wait(function() return done end, method)
  if failure then
    assert(err and tostring(err):find(failure, 1, true), vim.inspect({err, body}))
    return tostring(err)
  end
  assert(not err, tostring(err))
  return body
end
local function named(rows, name)
  for _, row in ipairs(rows) do
    if row.name == name then return row end
  end
  error("missing " .. name)
end
local function variables(ref)
  return request("variables", {variablesReference = ref}).variables
end

vim.cmd.edit(vim.fn.fnameescape(case.launch.source))
local source_buf = vim.api.nvim_get_current_buf()
for _, line in ipairs({case.breakpoint, case.comment}) do
  vim.api.nvim_win_set_cursor(0, {line, 0})
  dap.set_breakpoint()
end
dap.adapters.holdfast = {
  type = "executable", command = case.command[1], args = vim.list_slice(case.command, 2),
}
dap.run(vim.tbl_extend("force", case.launch, {
  name = "HoldFast packet control", type = "holdfast", request = "launch",
}))
wait(function() return stop and stop.reason == "entry" and dap.session().current_frame end, "entry")
local dispositions = {}
for _, bp in ipairs(require("dap.breakpoints").get()[source_buf]) do
  dispositions[tostring(bp.line)] = bp.state and bp.state.verified
end
assert(dispositions[tostring(case.breakpoint)] == true and dispositions[tostring(case.comment)] == false,
  vim.inspect(dispositions))
observed.breakpoints = dispositions

dap.continue()
local before = frame_at(case.breakpoint)
local thread = assert(dap.session().threads[stop.threadId])
observed.thread = thread.name
observed.stack = vim.tbl_map(function(frame) return frame.name end, thread.frames)
observed.pc = before.instructionPointerReference
local erased = named(before.scopes, "Erased / Ghost Terms").variablesReference
observed.erased = named(variables(erased), "payload_proof").value
local caps = named(before.scopes, "CHERI Capability Observations").variablesReference
local c13 = named(variables(caps), "c13").variablesReference
local fields = variables(c13)
observed.tag = named(fields, "tag").value
observed.before_length = named(fields, "length").value
dap.step_into()
local after = frame_at(case.breakpoint + 1)
observed.after_length = request("evaluate", {frameId = after.id, expression = "c13.length"}).result
observed.base = request("evaluate", {frameId = after.id, expression = "c13.base"}).result
observed.stale_frame = request("scopes", {frameId = before.id}, "stale")
observed.stale_variable = request("variables", {variablesReference = c13}, "stale")
observed.write = request("evaluate", {frameId = after.id, expression = "x1 = 0"}, "read-only")
dap.step_over()
frame_at(case.breakpoint + 2)
dap.step_out()
observed.caller = frame_at(21).name
dap.continue()
wait(function() return dap.session() == nil and exited ~= nil end, "exit and termination")
observed.exit_code = exited
assert(vim.fn.writefile({vim.json.encode(observed)}, case.observations) == 0)
