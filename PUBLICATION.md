# Publication snapshot

The December 1, 2026 update publishes the static portfolio applications, the dynamic matrix factor counterexample, and the DCC-ePOET results from local research commit `3c8814b960154e22f5595edd326a3b7c1d053678`. The [November 25 snapshot](https://github.com/freelikewind-cjk/lean-poet/tree/d82b52f33a4a3c135b30703fa7f659419cbc5718) records the earlier POET formalization.

On December 1, Lean 4.35.0 completed the full project build (3,887 jobs). Three audit runs checked all 1,109 declarations in the dynamic audit, 31 in the budget-constrained portfolio audit, and 20 in the fixed-exposure audit. Their dependencies used only `propext`, `Classical.choice`, and `Quot.sound`. The rational calculation in the dynamic matrix factor note also reproduced both directional variance comparisons. [Verification record](evidence/2026-12-01-publication-checks.json) · [Dynamic audit output](evidence/dynamic-theorems-axioms.txt) · [Reproduction instructions](SETUP.md)

The [results and source audit](DYNAMIC-THEOREMS-AUDIT.md) identifies the exact hypotheses, the remaining general DCC-ePOET rate problem, and the coverage of prior-art searches through November 30. The source-level covariance interpretation uses the documented zero-factor-mean condition. Statements using ordinary probabilities rely on the documented measurability results.

Two full lean-CKSD source snapshots used only for prior-art inspection are not redistributed here because a license was not found in the inspected repository root. Their pinned source URLs and substantive comparisons remain in `ECOSYSTEM-AUDIT.md` and `POET-NOVELTY-AUDIT.md`. They are not proof dependencies. AxiomMath prior-art snapshots retain their attribution and Apache-2.0 license in `vendor/AxiomMath-LICENSE`. StatLean adaptations retain `vendor/StatLean-LICENSE` and their source notices.

No new license grant for this project's original code is selected by this publication; the existing third-party licenses continue to apply to their respective material.
