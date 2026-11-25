# Full POET precision closure: source connection completed

The source assembly described below is now implemented in PrecisionSourceBounds,
POETPrecisionEvents, POETPrecisionAsymptotic, and POETPrecision. POETTheorem32
bundles entrywise, relative Frobenius, and conditional full-precision conclusions
for one actual selected estimator and one fixed threshold multiplier. The final
endpoints derive the needed recovery and residual rates internally. Original
growth, mixing, and IC1/IC2 conditions are retained. The full nontrivial source instance and dense baseline-rate separation are now
implemented. Final source-fidelity and bounded novelty audits are in
POET-SOURCE-FIDELITY.md and POET-NOVELTY-AUDIT.md; final validation is recorded
in POET-FINAL-REVIEW.md. Global firstness is not claimed.
The following construction records how the completed source connection works.

## Deterministic route

For A=LLᵀ+V and Sigma=BBᵀ+N, let E=L−BR and D=RRᵀ−I.
The exact identity is

`A−Sigma = L Eᵀ + E Rᵀ Bᵀ + B D Bᵀ + (V−N)`.

Resolvent multiplication pairs the first term with A^-1 L and the next two
with Bᵀ Sigma^-1. `PrecisionLoading` proves

`(BBᵀ+N)^-1 B = (B−(BBᵀ+N)^-1 N B)(BᵀB)^-1`.

This gives inverse-loading norm O(1/sqrt(p)) from a Gram lower bound d*p,
bounded residual covariance, and loading norm O(sqrt(p)). No small absolute
error of the full covariance is required. `PrecisionSpectrum` converts the
ordered population eigenvalue hypothesis to Coercive, includes diagonal
coercivity for the actual PCA Gram, and proves the inverse-sqrt(p) scale.

`PrecisionRowBounds.full_precision_row_bound` consumes

- inverse norms bounded by alpha and beta;
- inverse-loading norms bounded by u/sqrt(p), v/sqrt(p);
- population loading norm bounded by b*sqrt(p);
- row loading error at most l, alignment Frobenius defect at most a≤1;
- residual operator error at most r.

It returns `(u*beta+2*alpha*v)*l + alpha*b*v*a + alpha*beta*r`.
This is a finite deterministic interface, not a new statistical assumption
to be exposed in the final source theorem.

## Implemented source assembly

Use b=sqrt(K)*S.C. Derive the loading norm bound from `G.loading_bound`
and `matrixFrobenius_le_sqrt_rows`; do not assume it. On l≤1, a≤1,
the actual fixed-K loadings satisfy ‖L‖≤(2b+1)sqrt(p).

With the primitive residual coercivity kappa>0, residual error
r≤min(kappa/2,1) implies V coercive at kappa/2, norm V≤S.N+1,
and A positive definite. The population full matrix is coercive at kappa.
Hence alpha=1/(kappa/2), beta=1/kappa.

The original population Gram eigenvalue lower bound is 4*S.d*p;
we may weaken it to S.d*p using `coercive_mono`. For actual L,
`pcaLoadings_gram` is diagonal with the selected top eigenvalues.
On every such eigenvalue≥S.d*p, `coercive_diagonal` gives the same
Gram lower bound. Its bad-event probability is bounded by
`G.selection_spectrum_tail hlarge`, where eventually S.N≤2*S.d*p;
`S.spectralFailure_tendsto K hT` sends this failure to zero.

Then set

`u = (1+(S.N+1)/(kappa/2))*(2b+1)/S.d`,
`v = (1+S.N/kappa)*b/S.d`.

The actual selected estimator equals L Lᵀ+V on the count-correct event
by `selectedPOETCovariance_eq_fixed_loading_on_count`. Preserve the
actual selected estimator on the wrong-count event. Define its actual
full inverse error and prove measurability via `real_matrix_inverse_measurable`.

Combine five failure events with delta/5 budgets: count, loading,
alignment, residual, and loading spectrum. On the complement, prove both
actual invertibility and the displayed linear precision bound. Loading and
alignment thresholds vanish; residual threshold vanishes only under the
explicit full sparse-rate→0 hypothesis. Do not omit that condition.

For approximate sparsity use the already-proved lower budget m≥c^q
and `loading_le_sparse_rate`; for exact sparsity use k≥1. Invoke the
actual residual source endpoints internally, keeping C0 chosen before
the failure budget. Derive a joint tail bound for singularity OR excess
inverse error, then the singular probability limit, O_P rate, and
inverse consistency. This closes the remaining mathematical part of
Theorem 3.2. The later TernaryPOETInstance discharges the full source model;
final source-fidelity and bounded novelty audits are linked at the top.
