import PoetFormal.Gaussian

#check PoetFormal.gaussian_psi2
#check PoetFormal.gaussian_mean_zero
#print axioms PoetFormal.gaussian_psi2
#print axioms PoetFormal.gaussian_mean_zero
#print axioms PoetFormal.gaussian_subGaussian
#print axioms PoetFormal.gaussian_vector_psi2

open MeasureTheory ProbabilityTheory Real PoetFormal
open scoped NNReal

-- A genuinely nonconstant Gaussian law, not merely an abstract assumption.
example : HasOrliczPsi2Bound id (gaussianReal 0 1) (2 * sqrt 2) := by
  simpa using gaussian_psi2 (HasLaw.id (μ := gaussianReal 0 1)) (by norm_num : (0 : ℝ≥0) < 1) le_rfl

-- A degenerate coordinate is also admitted by the same positive upper bound.
example : HasOrliczPsi2Bound id (gaussianReal 0 0) (2 * sqrt 2) := by
  simpa using gaussian_psi2 (HasLaw.id (μ := gaussianReal 0 0))
    (by norm_num : (0 : ℝ≥0) < 1) (by norm_num : (0 : ℝ≥0) ≤ 1)
