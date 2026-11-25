# Bickel–Levina statistical extension: proof specification

Status: complete within the explicitly high-dimensional approximate-sparsity scope in SOURCE-FIDELITY.md. Full Verify.ps1 -IncludeStats passed on 2026-11-09 at 23:31 +08:00: 46 transitive axiom audits and 20 examples. Independent final review: Ready, no Critical/Important findings; one nonblocking example-coverage suggestion is recorded. Baseline commit 7d815ce remains recoverable on research/threshold-core; research/bickel-levina preserves the statistical proof commits. This is not a claim to all cases of the printed Theorem 1 or worldwide novelty.

## Source and selection

Peter J. Bickel and Elizaveta Levina, *Covariance regularization by thresholding*, Annals of Statistics 36(6), 2577–2604, December 2008; received October 2007, revised February 2008. Fixed source: https://arxiv.org/pdf/0901.3079 (29-page journal reprint, uploaded January 2009). Theorem 1, reprint p.6, uses centered sample covariance and row-wise approximate sparsity. Section 2.3, reprint p.9, extends the argument to uniform exponential-square moments. We first formalize a finite-sample version of this statistical argument, then derive its rate. A finite-sample bound alone is not advertised as the exact asymptotic theorem.

The five pinned libraries in repository-lock.json do not supply this complete statement in the inspected sources. The statopia threshold consistency declaration is an axiom with conclusion True. Expanded search found a sixth repository, lean-CKSD, with a proved deterministic exact-sparsity bound, so that component is not a novelty claim. Prove2Me's completed-list mission “High-Dimensional Statistics V: Thresholding-Based Covariance Estimation” concerns Wainwright's exact sparsity result (2019, Theorem 6.23). It presents a sorry statement template and a PROVED badge; neither justifies claiming the proof absent. Actual submission source requires a separately authenticated API account. No global absence claim is authorized by these searches; ECOSYSTEM-AUDIT.md states the bounded result.

## Mathematical statement

Let n>0, p finite, and X_t: Ω → (Fin p → ℝ), t∈Fin n, be measurable independent random vectors on a probability space. Coordinates within each vector may be correlated. Assume each coordinate has mean zero, all rows have the same second moments Σ_ij, and for a fixed K>0,

E exp(X_ti²/K²) ≤ 2.

This exponential moment is a lower Lebesgue integral in Lean, avoiding the Bochner nonintegrable junk value. Identical distributions imply the equal-second-moment condition; the finite theorem permits the slightly broader independent common-covariance model.

Define barX_i=n⁻¹Σ_t X_ti, S⁰_ij=n⁻¹Σ_t X_ti X_tj, and S_ij=n⁻¹Σ_t(X_ti−barX_i)(X_tj−barX_j). Prove S=S⁰−barX barXᵀ; S is not defined merely by an assumed error bound.

Set B=K²+2K²/log 2 and A=K/√(log 2). For r,s≥0 define

F(n,b,t)=2 exp(−(1/64) min((nt)²/(nb²),nt/b)).

The required first finite-sample statement is

P(∃i,j, |S_ij−Σ_ij| > r+s²) ≤ p² F(n,B,r)+p F(n,A,s).

Derive this from the sample hypotheses using product exponential moments, centering, Bernstein and a finite union bound. Do not introduce concentration as a hypothesis of the final theorem.

For Λ=2(r+s²), hard-threshold S entrywise. If 0<q<1 and each row Σ_j|Σ_ij|^q≤m, prove

P(‖T_Λ(S)−Σ‖₂ > 3mΛ^(1−q)) ≤ p²F(n,B,r)+pF(n,A,s).

Also retain q=0 separately using support cardinalities. In the inverse corollary require a true quadratic-form lower bound κ>0 and ε=3mΛ^(1−q)<κ; prove positive definiteness and existence of actual inverses on the same event, with inverse error ≤ε/[κ(κ−ε)].

## Rate and source fidelity

Choose r=B(8√(u/n)+64u/n), s=A(8√(u/n)+64u/n). Each scalar tail is ≤2 exp(−u), yielding the matrix failure bound 2(p²+p)exp(−u). Taking u of order log p plus a confidence parameter yields covariance threshold of order K²√(log p/n) when log p/n is small, and the original weak-sparsity rate m(log p/n)^((1−q)/2).

The final asymptotic bridge must state all growth assumptions. In particular m times the rate must tend to zero for consistency and inverse stability. A proof restricted to p→∞ must be labeled as such; bounded p must be treated separately before claiming the full printed Theorem 1. Our hard threshold deletes equality whereas the reprint retains equality; either prove the inclusive version for source matching or explicitly retain this conventional finite-sample variant without claiming literal equivalence.

## Acceptance

- Lean 4.35.0 and the existing locked mathlib/StatsMLlib commits only.
- Real L2 operator norm, genuine sample and population quantities, no coordinate independence.
- No sorry/admit/new proof axioms; transitive #print axioms must contain only propext, Classical.choice, Quot.sound.
- Compile each module, then final full build and nondegenerate/correlated-sample checks.
- Gaussian/source assumption bridge and asymptotic bridge are required before describing the result as the original Bickel–Levina theorem.
- Preserve evidence and distinguish completed finite-sample statements from outstanding source bridges.
