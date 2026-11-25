# Covariance extension execution ledger

Spec: extension-feasibility.md, refined by the user's requirement of complete Lean formalization of existing mathematics (not mathematical novelty).
Base: 8baa726. Existing research branch is isolated from the preserved statistical baseline.

1. Prove centered observation-error propagation from actual sample definitions.
2. Combine actual independent-sample concentration, error-energy probability budget, and inclusive thresholding into noisy_threshold_covariance_confidence.
3. Prove noisy_decision_excess_confidence for same-data, measurable approximate decision rules, reusing the matrix estimate. Include exact noiseless and exact-solver special cases and source comparisons.
4. Audit theorem assumptions, source fidelity, current library overlap, axiom dependencies; run the full verification and one fresh final review.

Interface audit: task 1 produces entry error delta+2sqrt((V+delta)E)+E; task 2 consumes it at threshold twice that error and produces operator error with alpha+beta failure; task 3 consumes exactly that bound. E is a mean-square budget (eta squared in the feasibility document).
Ruling: use E directly in Lean to avoid unnecessary square-root rewriting; this is the same hypothesis and conclusion with E=eta^2, not a weaker theorem.
Ruling: formalize the specified finite-sample chain, explicitly distinguish it from full Fan-Liao-Mincheva dependent-time-series/adaptive-threshold Theorem 2.1; do not claim the full original theorem or global firstness from limited search.
Ruling: Lean theorem statements and kernel compilation serve as proof tests, plus nonvacuous example instantiation and axiom audit. No executable statistical mock tests.

Notification track: 2026-11-10 plugin search Dot returned no plugins. Browser control of IAB, existing Edge tab, and new IAB tab each timed out after 30 seconds. No mobile notification sent; no delivery claim. This blocker does not block local Lean work.

Task 1: complete. ObservationError.lean centered algebra compiled with no placeholders.
Task 2: complete. noisy_threshold_covariance_confidence and its jointly Gaussian specialization built successfully in covariance-decision-build-04.txt.
Task 3: main theorem complete. noisy_decision_excess_confidence and compact minimizer existence built successfully in the same run. Ten axiom checks all show only the standard three axioms. Boundary audit initially failed because a redundant tactic ran after simp closed a goal; removed it without changing the statement.
Task 4: in progress. Full nonconstant correlated Gaussian model, full regression suite and final independent review pending.

Task 4 update: full correlated Gaussian example compiled successfully (correlated-gaussian-03.txt), standard three axioms only. Proof commit 95956a6. Full Verify.ps1 -IncludeStats is live; do not report its old summary as current.
Final review: fresh-context covariance_extension_review found no Critical/Important issues. Details in EXTENSION-REVIEW.md.
Final: minor (deferred): no concrete data-dependent solver example instantiating B; generic theorem and deterministic bridge are proved, and A has a concrete statistical model.
Final: minor (deferred): example error budget E=1 is valid but looser than 1/n.
Final: Ruling: global firstness is not certified by a bounded search; retain scoped novelty wording, at the cost of not claiming an absolute first.
Final: Ruling: full POET/factor residual estimation and general measurable solver construction are outside this specified chain; assumptions and source differences remain explicit.

Notification blocker update: native Edge access was explicitly stopped by Computer Use because it could not determine the browser URL confidently enough to enforce policy. No further UI operations were attempted. No Dot message was sent. The goal remains active.

Task 4: complete. Full Verify.ps1 -IncludeStats exited 0 at 2026-11-10T12:19:34+08:00; 57 axiom checks, 27 boundary/model examples; current summary and logs inspected. Independent review has no Critical/Important findings. Proof revision 95956a6. No code changes after the successful run.
Remaining external item: Dot phone notification is not connected or delivered. This does not change the verified Lean result, and the overall active goal is not claimed fully achieved.
