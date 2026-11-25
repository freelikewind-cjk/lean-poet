# Source statement and formal scope

Source: Peter J. Bickel and Elizaveta Levina, *Covariance regularization by thresholding*, Annals of Statistics 36(6), 2577–2604, December 2008. Received October 2007; revised February 2008. The January 2009 arXiv date is the reprint upload date. [Fixed journal reprint](https://arxiv.org/pdf/0901.3079), Theorem 1 and (6)–(9), p.6; exponential-square extension, §2.3, p.9. Local PDF and full text are in `../../work/papers/`.

## Delivered statistical statement

For sample size n=t+1 and dimension p_t tending to infinity, independently sampled centered Gaussian vectors have common covariance Σ_t. Coordinates within one vector need not be independent. Assume a fixed positive diagonal bound V, a fixed 0<q<1, row bound ∑j |Σ_t,ij|^q≤m_t, and log(p_t)/n→0. Fix M' sufficiently large depending only on V. Form the actual centered sample covariance, then retain entries whose absolute values are at least M'√(log(p_t)/n).

`gaussian_source_covariance_isBigO` proves, with the true Euclidean operator norm,

‖T(S_t)−Σ_t‖ = O_P(m_t (log(p_t)/n)^((1−q)/2)).

The definition of O_P explicitly quantifies every positive failure budget and an eventual probability bound. Different sample spaces at each n are permitted. The threshold multiplier M' is fixed before the failure budget; it is not silently retuned in the limit argument. The stronger finite result `gaussian_source_covariance_log_tail` bounds the probability of exceeding 3(M')^(1−q) times this rate by 4/p², whenever n≥4 log p. The constant is deliberately conservative.

If the full sparse rate tends to zero, `gaussian_source_covariance_consistent` proves convergence to zero in probability. If in addition Σ_t has a uniform positive quadratic-form lower bound κ, `gaussian_source_inverse_isBigO_and_consistent` gives the same order for the genuine inverse error and its convergence to zero. `gaussian_source_inverse_eventually` separately controls the probability of failure of positive definiteness, invertibility, or the inverse error bound. Thus totalized matrix inversion at a singular matrix cannot make the conclusion vacuous.

## Proof chain and exact correspondences

| Source component | Formal implementation | Evidence supplied by the proof |
|---|---|---|
| Gaussian observations, diagonal bound | Gaussian.lean; gaussian_source_covariance_log_tail | Genuine HasGaussianLaw → scalar Gaussian law → MGF → exponential-square bound; variance identified with covariance diagonal |
| Equation (6), sample demeaning | SampleCovarianceBasic.lean | S is defined by the centered sample sum; S=S⁰−barX barXᵀ is proved |
| Equations (8)–(9), entry concentration | SampleCovariance.lean | Independent sample vectors → independent products/means → Bernstein → p²+p union bound |
| Approximate sparsity, 0<q<1 | InclusiveThreshold.lean | Row ℓq sum converts entry error to Euclidean operator norm |
| Printed equality convention | inclusiveHardThreshold | Retains both +threshold and −threshold, unlike the earlier deterministic variant |
| Theorem 1 rate | Rates.lean; Consistency.lean | Explicit finite constants, fixed threshold, p→∞, log p/n→0, actual O_P quantifiers |
| Inverse part | inverse_stability; gaussian_source_inverse_eventually | Positive definiteness and actual units, followed by resolvent error bound |

## Boundaries resolved explicitly

1. The delivered source theorem is the **high-dimensional approximate-sparsity version**, not every case of the printed Theorem 1. The hypothesis p→∞ is explicit. For bounded p, the bound 4/p² does not tend to zero, so the present limit proof does not cover that regime. The existing confidence-parameter finite-sample theorem still applies to bounded p. In particular, blindly using log p at p=1 would give a zero rate and is not a valid general scalar estimation claim. A bounded-p O_P theorem is not advertised here.
2. Exact sparsity q=0 is already covered by the separate finite-sample support-cardinality theorem in BickelLevina.lean, avoiding the wrong Lean interpretation of 0^0. It is not included in the new 0<q<1 Gaussian asymptotic theorem. This distinction is visible in both theorem signatures and the README.
3. The inverse statement explicitly assumes m_t(log p/n)^((1−q)/2)→0. This is the condition that eventually makes the perturbation smaller than κ; log p/n→0 alone does not imply it when m_t grows. No assertion about the printed inverse theorem outside this regime is made.
4. Independence plus common Gaussian second moments is allowed in place of an explicit identical-distribution field. This includes the source iid model and does not impose independence among coordinates. Measurability is explicit. Degenerate Gaussian coordinates are permitted; V is a positive common upper bound, not a lower bound on coordinate variance.
5. The proof is of an established statistical result, not a new statistical theorem. The library-gap claim is bounded to the inspected repositories and artifacts. The exact deterministic sparse-support bound has an existing lean-CKSD implementation; the added claim is the complete centered approximate-sparsity statistical chain. See ECOSYSTEM-AUDIT.md.

These boundaries define what can be claimed from the checked declarations. They do not turn finite-sample bounds into a proof of the entire POET method, nor assert a worldwide first formalization.
