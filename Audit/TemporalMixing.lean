import PoetFormal.FactorTemporal

open MeasureTheory
open scoped BigOperators

#print axioms PoetFormal.Mixing.summable_exp_neg_rpow
#print axioms PoetFormal.Mixing.abs_covariance_le_sqrt_alpha
#print axioms PoetFormal.Mixing.abs_covariance_le_exp
#print axioms PoetFormal.Mixing.summable_covarianceEnvelope
#print axioms PoetFormal.Mixing.sum_covarianceEnvelope_le_tsum
#print axioms PoetFormal.Mixing.IsStrictlyStationary.comp
#print axioms PoetFormal.Mixing.IsStrictlyStationary.integral_mul_shift
#print axioms PoetFormal.Mixing.alpha_process_comp_le
#print axioms PoetFormal.Mixing.mixing_bound_of_positive_lags
#print axioms PoetFormal.Mixing.stationary_integral_mul_le
#print axioms PoetFormal.meanResidualGram_le_envelope
#print axioms PoetFormal.temporal_covariance_sum_bound
#print axioms PoetFormal.pca_temporal_bound_of_joint_mixing

-- The source allows stretched exponentials slower than geometric decay.
example : Summable (fun n : ℕ => Real.exp (-(2 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) :=
  PoetFormal.Mixing.summable_exp_neg_rpow (by norm_num) (by norm_num)

-- The positivity condition on the exponent is essential: at r = 0 the
-- summands are a fixed positive number, including at n = 0 in Lean.
example : ¬ Summable (fun n : ℕ => Real.exp (-(2 : ℝ) * (n : ℝ) ^ (0 : ℝ))) := by
  simp only [Real.rpow_zero, mul_one]
  simpa using (show ¬ Summable (fun _ : ℕ => Real.exp (-2 : ℝ)) by
    simp [summable_const_iff, Real.exp_ne_zero])

-- Arbitrary measurable coordinates inherit stationarity, including a
-- residual coordinate extracted from a larger joint factor/residual vector.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p K : ℕ}
    (Z : ℤ → Ω → (Fin p → ℝ) × (Fin K → ℝ))
    (hs : PoetFormal.Mixing.IsStrictlyStationary Z μ)
    (hm : ∀ s, Measurable (Z s)) (i : Fin p) :
    PoetFormal.Mixing.IsStrictlyStationary (fun s ω => (Z s ω).1 i) μ :=
  hs.comp hm ((measurable_pi_apply i).comp measurable_fst)
