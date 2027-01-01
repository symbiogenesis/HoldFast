# SPDX-License-Identifier: Apache-2.0
"""Project the [bounded request](../../docs/extensions/handlers-async.md#bounded-request-replay)
and check the exact reaction table before compiling it.
"""

from pathlib import Path

from toolchain import handler_certificate, handler_request_native, handler_source, parser
from toolchain.ast import source_text
from toolchain.hashing import sha256_bytes

type Code = list[tuple[int, int, int]]
UNITS = ("handler_async_laws", "handler_scope", "handler_request", "handler_reactions", "handler_storage", "handler_delivery",
         "handler_rounds", "handler_rotation", "handler_visitor", "handler_cadence", "handler_lease", "handler_budget",
         "handler_dispatch", "handler_restart", "handler_service", "handler_batch", "handler_campaign", "handler_drain",
         "handler_turnover")
AUDIT = (
    "HandlerScope.at_index", "HandlerScope.every_ticket", "HandlerScope.tail_cost",
    "HandlerScope.release", "HandlerScope.withheld", "HandlerScope.mixed",
    "HandlerRequest.protocol", "HandlerRequest.commit_once", "HandlerRequest.early",
    "HandlerRequest.child_result", "HandlerRequest.cleanup_trace", "HandlerReactions.attained",
    "HandlerReactions.resource_exits", "HandlerReactions.unambiguous", "HandlerStorage.every_prefix",
    "HandlerDelivery.all_prefixes", "HandlerDelivery.duplicate_site", "HandlerWitness.online",
    "HandlerRounds.exact_completion", "HandlerRounds.once", "HandlerRounds.stale", "HandlerRounds.exhausted",
    "HandlerRounds.reachable", "HandlerRounds.protected_exit", "HandlerRounds.controls",
    "HandlerRotation.isolated", "HandlerRotation.complete", "HandlerRotation.tight", "HandlerWitness.rotation",
    "HandlerWitness.image", "HandlerWitness.cuts", "HandlerWitness.capacity",
    "HandlerWitness.exits", "HandlerWitness.duration_bound",
    "HandlerVisitor.simulation", "HandlerVisitor.store_law", "HandlerVisitor.bad_rows",
    "HandlerCadence.projection", "HandlerCadence.accounting", "HandlerCadence.exact_bound",
    "HandlerLease.healthy", "HandlerLease.receipt", "HandlerLease.stale", "HandlerLease.quarantined",
    "HandlerLease.exhausted", "HandlerLease.gate_controls", "HandlerWitness.machine",
    "HandlerWitness.schedule", "HandlerWitness.lease", "HandlerWitness.protected",
    "HandlerWitness.machine_bounds", "HandlerWitness.campaign", "HandlerWitness.conservation",
    "HandlerBudget.tight", "HandlerBudget.classified",
    "HandlerDispatch.masked", "HandlerDispatch.wrong_ticket", "HandlerDispatch.certificate",
    "HandlerDispatch.sound", "HandlerDispatch.progress", "HandlerWitness.service",
    "HandlerRestart.exact_gate", "HandlerRestart.across_restart", "HandlerRestart.across_collection",
    "HandlerRestart.occupancy", "HandlerWitness.lifetime", "HandlerRestart.held", "HandlerRestart.exhaustion", "HandlerWitness.restart",
    "HandlerService.control_key", "HandlerService.cancellation", "HandlerService.isolation",
    "HandlerService.tight", "HandlerWitness.pair", "HandlerBatch.admission", "HandlerBatch.refusal",
    "HandlerBatch.collection", "HandlerBatch.stale_pair", "HandlerBatch.recovery_gate",
    "HandlerBatch.overhead", "HandlerWitness.batch",
    "HandlerBatch.encoded_admission", "HandlerBatch.encoded_collection",
    "HandlerBatch.encoded_restart", "HandlerBatch.increment_bound",
    "HandlerCampaign.advance", "HandlerCampaign.execute_pair", "HandlerWitness.paired_campaign",
    "HandlerDrain.certificate", "HandlerDrain.boundaries", "HandlerDrain.gate",
    "HandlerDrain.drain", "HandlerDrain.tight", "HandlerWitness.drain_pair",
    "HandlerTurnover.charged", "HandlerTurnover.latched", "HandlerTurnover.peak",
    "HandlerWitness.cancel_campaign",
)


def project(compiled: parser.Build, source: bytes) -> tuple[int, int, dict[str, object]]:
    source_text(source)
    tree = parser.parse_source(compiled, source, surface=True)["ast"]
    if not isinstance(tree, dict):
        raise TypeError("expected request module")
    at = handler_source.node_at
    submit = at(source, tree, "declarations", 2)
    helper = at(source, submit, "body", "statements", 0, "value")
    scope = at(source, submit, "body", "statements", 1)
    child = at(source, scope, "body", "statements", 0, "value")
    x, y = (handler_source.literal(source, at(source, call, "value", "arguments", 0, "value"), 255)
            for call in (helper, child))
    shape = f"""module Request;
async Nat Read(Nat input);
async Nat Check(Nat input);
public async Nat Submit() {{
    let first = await Read({x});
    scope () {{
        let work = spawn Check({y});
        let second = await work;
        return commit (first + second);
    }}
}}
on cancel {{ return (); }}
""".encode("ascii")
    expected = parser.parse_source(compiled, shape, surface=True)["ast"]
    handler_source.match_tree(source, tree, expected, tree, "bounded request")
    origins = {
        "helper": helper["span"], "spawn": child["span"],
        "join": at(source, scope, "body", "statements", 1, "value")["span"],
        "commit": at(source, scope, "body", "statements", 2, "value")["span"],
        "cleanup": at(source, submit, "cancel")["span"],
    }
    return x, y, origins


def lower() -> Code:
    """Lay out the true arm first. A false test jumps over the entire arm."""
    events = ("enter", "park_helper", "take", "drop", "full", "spawn", "park_child", "ok",
              "failed", "cancelled", "accept", "commit", "late", "cleanup", "repeat", "release")
    charges = {"park_helper": 5, "park_child": 7, "cleanup": 3, "commit": 2}

    def act(name: str, tail: Code) -> Code:
        return [(1, events.index(name), charges.get(name, 1)), *tail]

    def ask(site: int, yes: Code, no: Code) -> Code:
        return [(0, site, len(yes)), *yes, *no]

    held = [(2, 4, 0)]

    def gate(status: int) -> Code:
        return ask(11, held, act("release", [(2, status, 0)]))

    def cleanup(status: int) -> Code:
        tail = ask(10, held, gate(status))
        return act("cleanup", ask(7, act("repeat", tail), tail))

    cancel = act("accept", cleanup(1))
    final = ask(8, cancel, act("commit", ask(9, act("late", gate(0)), gate(0))))

    def join(pending: bool) -> Code:
        stopped = ask(6, act("failed", cancel), act("cancelled" if pending else "ok", cancel))
        completed = ask(6, act("failed", cleanup(2)), act("ok", final))
        return ask(5, stopped, completed)

    child = act("spawn", ask(4, act("park_child", join(True)), join(False)))
    ready = act("take", ask(3, act("full", gate(3)), child))
    drop = act("drop", cancel)
    delayed = act("park_helper", ask(2, drop, ready))
    return ask(0, drop, act("enter", ask(1, delayed, ready)))


def witness(code: Code, x: int, y: int, ticks: int) -> str:
    table = ";\n  ".join(f"({op}, {arg}, {delta})" for op, arg, delta in code)
    return f"""(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
Require Import handler_request handler_reactions handler_storage handler_delivery handler_rotation.
Require Import handler_visitor handler_cadence handler_lease handler_budget handler_dispatch handler_restart handler_service.
Require Import handler_batch handler_campaign handler_drain handler_turnover.
Import ListNotations HandlerRequest HandlerReactions HandlerStorage.
Definition table := [{table}].
Theorem image : map encode (lower request) = table.
Proof. reflexivity. Qed.
Definition exact_image : table = HandlerVisitor.binary request := eq_sym image.
Definition machine := fun ms => HandlerVisitor.terminal_state table {x} {y} ms exact_image.
Definition machine_bounds := fun ms => HandlerVisitor.bounds table {x} {y} ms exact_image
  (proj1 (Nat.leb_le {x} 255) eq_refl) (proj1 (Nat.leb_le {y} 255) eq_refl).
Definition schedule := fun slots jobs limit =>
  HandlerCadence.rotation table {x} {y} slots jobs limit exact_image.
Definition lease := fun i n ms => HandlerLease.lifecycle table {x} {y} i n ms exact_image.
Definition protected := fun i acts => HandlerLease.invariant table {x} {y} i acts exact_image.
Definition campaign := fun i acts => HandlerBudget.campaign table {x} {y} i acts exact_image.
Definition pair := fun k n m a b gaps g =>
  HandlerService.rotation table {x} {y} k n m a b gaps g exact_image.
Definition batch := fun k n m a b gaps g p =>
  HandlerBatch.batch table {x} {y} k n m a b gaps g p exact_image.
Definition drain_pair := fun k n m l r a b c d gaps g p =>
  HandlerDrain.pair table {x} {y} k n m l r a b c d gaps g p exact_image.
Definition cancel_campaign := fun g p =>
  HandlerTurnover.campaign table {x} {y} g p exact_image.
Definition paired_campaign := fun g p =>
  HandlerCampaign.campaign table {x} {y} g p exact_image.
Definition lifetime := fun j cmds => HandlerRestart.lifetime table {x} {y} j cmds exact_image.
Definition restart := fun cmds => HandlerRestart.protected table {x} {y} cmds exact_image.
Definition service := fun i n offers =>
  HandlerDispatch.service table {x} {y} i n offers exact_image.
Definition conservation := HandlerBudget.conservation table {x} {y}.
Definition cuts := fun a => every_cut a request.
Definition capacity := fun p => bounded {x} {y} p
  (proj1 (Nat.leb_le {x} 255) eq_refl) (proj1 (Nat.leb_le {y} 255) eq_refl).
Definition rotation := fun o slots => HandlerRotation.rotation o slots {x} {y}.
Definition online := HandlerDelivery.adaptive_exits {x} {y}.
Definition exits := lowered_result {x} {y}.
Theorem duration_bound : bound request = {ticks}.
Proof. reflexivity. Qed.
"""


def qualify(root: Path, compiled: parser.Build, source: bytes) -> dict[str, object]:
    x, y, origins = project(compiled, source)
    code = lower()
    trials = handler_request_native.trials()
    ticks = max(row.ticks for row in trials)
    proof = handler_certificate.audit(root, UNITS, AUDIT, witness(code, x, y, ticks), sha256_bytes(source))
    native = handler_request_native.replay(root, code, trials, x, y)
    return proof | {
        "parser": compiled.receipt["scope"], "origins": origins, "inputs": [x, y],
        "committed_result": x + y, "rows": len(code), "max_ticks": ticks, "native": native,
    }
