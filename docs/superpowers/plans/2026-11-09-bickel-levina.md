# Bickel–Levina Statistical Proof Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:executing-plans to implement this plan task-by-task. User authorized autonomous planning and execution.

**Goal:** Prove a complete recognized sparse covariance estimation theorem from sample assumptions, with documented library-gap evidence.

**Architecture:** Reuse the already verified deterministic threshold and inverse modules. Derive coordinate product and mean concentration from StatsMLlib's scalar Bernstein theorem, assemble centered sample covariance, then apply the deterministic bounds and establish the literature rate.

**Tech Stack:** Lean 4.35.0; pinned mathlib and StatsMLlib; PowerShell verification.

**Spec:** ../../../bickel-levina-spec.md

## Global Constraints

- Preserve baseline 7d815ce; use research/bickel-levina.
- No new axioms, sorry, admit or assumed statistical error bounds in the final theorem.
- Only rows are independent; retain correlated coordinates and sample demeaning.
- All imported proof dependencies undergo transitive axiom audit.
- An incomplete bridge or bounded ecosystem search must be reported accurately.

## Review Focus

- Zero/constant variables must not exploit a nonintegrable Bochner exponential integral.
- n=0 is excluded; dimension-zero and sparse zero covariance use strict failure events.
- Perfectly correlated coordinates must remain admissible.
- The sample centering term must actually appear in both the formula and tail bound.
- Finite-sample confidence tuning and fixed-threshold asymptotic statements are distinct.

### Task 1: Exponential moments and scalar concentration

Files: create PoetFormal/Concentration.lean and Audit/ConcentrationProbe.lean; modify lakefile.lean and lake-manifest.json.

Interfaces: `centeredPsi1Scale K := K+2*K/log 2`; `psi1_centered` takes AEMeasurable X and HasOrliczPsi1Bound X μ K and returns the bound for X−E X at centeredPsi1Scale K. `mean_bernstein` takes independent, centered, uniformly ψ1-bounded Fin n samples and returns F(n,K,t) for the empirical average. `psi2_as_psi1` derives scale K/√(log 2).

- [x] Build StatsMLlib.Probability.Concentration.SubExponential; audit bernstein_subExponential and HasOrliczPsi2Bound.mul.
- [x] Add the pinned local dependency, verifying the existing manifest revisions remain unchanged.
- [x] Write #check/#print axioms probes for intended declarations; run and observe missing declarations before implementation.
- [x] Implement the three interfaces using lower-integral Orlicz bounds and Bernstein.
- [x] Compile module and probe; audit standard axioms. Check a constant-zero variable with positive scale 1.
- [x] Commit the scalar foundation.

### Task 2: Actual centered sample covariance

Files: create PoetFormal/SampleCovarianceBasic.lean, PoetFormal/SampleCovariance.lean and Audit/SampleCovarianceProbe.lean.

Interfaces: `sampleMean X ω i`, `sampleSecondMoment X ω i j`, `sampleCovariance X ω i j`, `populationSecondMoment μ X i j`. `sampleCovariance_eq` expands to raw moment minus sample mean product; `sampleCovariance_symmetric` and `populationSecondMoment_symmetric` supply the matrix bridge. `sampleCovariance_entry_failure_le` returns the p²F+pF union bound in the spec.

- [x] State probes including an n=1 centered covariance equal to zero and a rank-one correlated-coordinate example.
- [x] Implement definitions and exact algebraic centering identity for n>0.
- [x] Transport row independence through measurable coordinate/product maps; center each product using its true expectation.
- [x] Apply Task 1 to products and means, then prove the union-bound statement.
- [x] Compile probes and inspect transitive axioms. Verify no coordinate-independence hypothesis appears.
- [x] Commit centered covariance concentration.

### Task 3: Complete finite-sample threshold and inverse theorems

Files: create PoetFormal/BickelLevina.lean; extend Audit/CoreProbe.lean and Verify.ps1.

Interfaces: `threshold_sampleCovariance_tail` uses only sample/distribution/sparsity assumptions and returns the bound in the spec. `threshold_sampleCovariance_inverse_tail` additionally takes coercivity κ and ε<κ, returning the same failure bound for definiteness and inverse stability.

- [x] Write explicit intended theorem probes with q∈(0,1), q=0 separate, r,s≥0, and strict failure events.
- [x] Compose sampleCovariance_entry_failure_le with existing threshold_margin_opNorm_bound; prove the inverse-event inclusion.
- [x] Prove the explicit confidence choice gives each F≤2exp(−u); check the zero-covariance edge case.
- [x] Compile full project and audit theorem dependency closure.
- [x] Commit the finite-sample theorem; label it precisely, without claiming the missing asymptotic bridge.

### Task 4: Original-source bridge, gap audit and final review

Files: create PoetFormal/Consistency.lean as needed; update bickel-levina-spec.md, README.md, ECOSYSTEM-AUDIT.md, PROGRESS.md and evidence/.

- [x] Broaden the bounded library search; inspect Prove2Me's public statement and artifact-access interface. Actual source requires separate Bearer authentication and is explicitly not claimed audited; see the ledger ruling and ECOSYSTEM-AUDIT.md.
- [x] Establish Gaussian-to-exponential-square assumptions (including degenerate coordinates), and the high-dimensional rate with explicit growth hypotheses.
- [x] Resolve inclusive threshold equality; explicitly scope the asymptotic theorem to p→∞ and 0<q<1. Bounded dimensions retain finite confidence bounds, not a claimed full printed Theorem 1; see SOURCE-FIDELITY.md and the ledger ruling.
- [x] Run Verify.ps1 -IncludeStats with new concentration and statistical theorem audits, preserving logs. Exit 0 at 2026-11-09 23:31 +08:00; 46 axiom checks, 20 examples.
- [x] Review all statement/source differences, hidden assumptions, nonvacuity and existing-library overlap.
- [x] Perform final independent review as required by executing-plans, fix actual issues, commit reproducible result. Ready; no Critical/Important findings. One deferred coverage suggestion is documented in DELIVERY-DECISIONS.md.

The high-dimensional approximate-sparsity deliverable is complete: Gaussian/source and asymptotic/inverse bridges, bounded library-gap audit, full verification and independent review. Proof commit 485ebe6 preserves the result. Limits of source scope and artifact access are explicit in SOURCE-FIDELITY.md and ECOSYSTEM-AUDIT.md.
