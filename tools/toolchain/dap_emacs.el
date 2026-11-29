;; SPDX-License-Identifier: Apache-2.0
(require 'dape)
(require 'json)

(defvar holdfast-dap-case
  (with-temp-buffer
    (insert-file-contents (getenv "HOLDFAST_DAP_CASE"))
    (json-parse-buffer :object-type 'plist :array-type 'list)))
(defvar holdfast-dap-stops nil)
(defvar holdfast-dap-exit nil)

(cl-defmethod dape-handle-event :before (_conn (_event (eql stopped)) body)
  (push (plist-get body :reason) holdfast-dap-stops))
(cl-defmethod dape-handle-event :before (_conn (_event (eql exited)) body)
  (setq holdfast-dap-exit (plist-get body :exitCode)))

(defun holdfast-dap-wait (predicate label)
  (let ((until (+ (float-time) 15)))
    (while (and (not (funcall predicate)) (< (float-time) until))
      (accept-process-output nil 0.02))
    (or (funcall predicate) (error "Waiting for %s" label))))

(defun holdfast-dap-call (conn command args &optional failure)
  (let ((dape--request-blocking t) body error)
    (dape-request conn command args
                  (lambda (response refusal) (setq body response error refusal)))
    (if failure
        (if (and error (string-search failure error)) error
          (error "%s did not refuse %S: %S" command failure (or error body)))
      (if error (error "%s refused: %s" command error) body))))

(defun holdfast-dap-named (name rows)
  (or (seq-find (lambda (row) (equal (plist-get row :name) name)) rows)
      (error "Missing %s" name)))

(defun holdfast-dap-variables (conn reference)
  (plist-get (holdfast-dap-call conn :variables (list :variablesReference reference)) :variables))

(defun holdfast-dap-frame (conn line source)
  (let ((frame (holdfast-dap-wait
                (lambda ()
                  (let ((frame (dape--current-stack-frame conn)))
                    (and (eq (plist-get frame :line) line) (plist-get frame :scopes) frame)))
                (format "frame and scopes at line %s" line))))
    (unless (equal (plist-get (plist-get frame :source) :path) source)
      (error "Unexpected frame source: %S" frame))
    frame))

(let* ((launch (plist-get holdfast-dap-case :launch))
       (cmd (plist-get holdfast-dap-case :command))
       (source (plist-get launch :source))
       (breakpoint (plist-get holdfast-dap-case :breakpoint))
       (comment (plist-get holdfast-dap-case :comment))
       (dape-debug t)
       (dape-request-timeout 15)
       observations conn)
  (find-file source)
  (dolist (line (list breakpoint comment))
    (goto-char (point-min))
    (forward-line (1- line))
    (dape-breakpoint-toggle))
  (dape (append (list 'command (car cmd) 'command-args (cdr cmd)
                      'command-cwd default-directory :type "holdfast" :request "launch")
                launch))
  (setq conn (car dape--connections))
  (holdfast-dap-wait
   (lambda () (and (equal (car holdfast-dap-stops) "entry")
                   (dape--current-stack-frame conn))) "entry")
  (let ((dispositions (make-hash-table :test 'equal)))
    (dolist (bp dape--breakpoints)
      (when (dape--source-breakpoint-p bp)
        (puthash (number-to-string (dape--breakpoint-line bp))
                 (if (plist-get (dape--breakpoint-id bp) conn)
                     (if (plist-get (dape--breakpoint-verified bp) conn) t :false)
                   :null)
                 dispositions)))
    (setq observations (list :breakpoints dispositions)))
  (dape-continue conn)
  (let* ((before (holdfast-dap-frame conn breakpoint source))
         (thread (dape--current-thread conn))
         (scopes (plist-get before :scopes))
         (erased (holdfast-dap-named "Erased / Ghost Terms" scopes))
         (caps (holdfast-dap-named "CHERI Capability Observations" scopes))
         (c13 (holdfast-dap-named "c13" (holdfast-dap-variables conn (plist-get caps :variablesReference))))
         (fields (holdfast-dap-variables conn (plist-get c13 :variablesReference)))
         (proof (holdfast-dap-named "payload_proof"
                                   (holdfast-dap-variables conn (plist-get erased :variablesReference)))))
    (setq observations
          (append observations
                  (list :thread (plist-get thread :name)
                        :stack (vconcat (mapcar (lambda (frame) (plist-get frame :name))
                                                (plist-get thread :stackFrames)))
                        :pc (plist-get before :instructionPointerReference)
                        :erased (plist-get proof :value)
                        :tag (plist-get (holdfast-dap-named "tag" fields) :value)
                        :before_length (plist-get (holdfast-dap-named "length" fields) :value))))
    (dape-step-in conn)
    (let* ((after (holdfast-dap-frame conn (1+ breakpoint) source))
           (frame-id (plist-get after :id)))
      (setq observations
            (append observations
                    (list :after_length (plist-get (holdfast-dap-call conn :evaluate
                                                                     (list :frameId frame-id :expression "c13.length"))
                                                   :result)
                          :base (plist-get (holdfast-dap-call conn :evaluate
                                                              (list :frameId frame-id :expression "c13.base"))
                                           :result)
                          :stale_frame (holdfast-dap-call conn :scopes (list :frameId (plist-get before :id)) "stale")
                          :stale_variable (holdfast-dap-call conn :variables
                                                             (list :variablesReference (plist-get c13 :variablesReference))
                                                             "stale")
                          :write (holdfast-dap-call conn :evaluate
                                                    (list :frameId frame-id :expression "x1 = 0") "read-only"))))))
  (dape-next conn)
  (holdfast-dap-frame conn (+ breakpoint 2) source)
  (dape-step-out conn)
  (setq observations (append observations (list :caller (plist-get (holdfast-dap-frame conn 21 source) :name))))
  (dape-continue conn)
  (holdfast-dap-wait (lambda () (and holdfast-dap-exit (not (jsonrpc-running-p conn))))
                     "exit and termination")
  (with-temp-file (plist-get holdfast-dap-case :observations)
    (insert (json-serialize (append observations
                                   (list :stops (vconcat (nreverse holdfast-dap-stops))
                                         :exit_code holdfast-dap-exit))))))
