import PoetFormal.ClippedBlockSplit
import PoetFormal.ClippingTransfer

open MeasureTheory ProbabilityTheory PoetFormal
open scoped BigOperators ENNReal ProbabilityTheory

#print axioms realClip_abs_le
#print axioms realClip_eq_self
#print axioms realClip_abs_le_self
#print axioms realClip_measurable
#print axioms realClip_difference_tail
#print axioms clip_integrable
#print axioms centeredClip_measurable
#print axioms centeredClip_abs_le
#print axioms centeredClip_integral_zero
#print axioms centered_change_L1
#print axioms integral_abs_indicator_le_sqrt
#print axioms sqrt_second_moment_le_L4
#print axioms tail_abs_integral_of_exp_tail
#print axioms clip_change_L1_of_exp_tail
#print axioms centeredClip_change_L1_of_exp_tail
#print axioms centeredClippedProcess_alpha_le
#print axioms centeredClippedProcess_stationary
#print axioms clipped_fourth_norm_le
#print axioms centered_sum_square_integral
#print axioms subset_covarianceEnvelope_le_tsum
#print axioms clipped_block_variance_le
#print axioms clipped_block_variance_of_exp_tails
#print axioms centeredClippedBlock_change_L1
#print axioms centeredClippedBlock_logLaplace_change
#print axioms abs_exp_remainder_sub_le
#print axioms centered_block_laplace_change_bound
#print axioms centered_block_logLaplace_change_bound
#print axioms clipped_leaf_logLaplace_of_exp_tails
#print axioms clipped_block_split_logLaplace
#print axioms realClip_remove_tail
#print axioms clip_original_L1_of_exp_tail
#print axioms clip_mean_bias_of_exp_tail
#print axioms original_block_bound_on_unclipped
#print axioms original_block_tail_of_clipped

namespace ClippingExample
noncomputable section

def law : Measure ℝ := (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
instance : IsProbabilityMeasure law := ⟨by
  norm_num [law]
  calc
    (3 / 4 : ℝ≥0∞) + 4⁻¹ = (3 + 1) * 4⁻¹ := by rw [add_mul, div_eq_mul_inv, one_mul]
    _ = 1 := by norm_num [ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = 3 / 4 * f 0 + 1 / 4 * f 1 := by
  rw [law, integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num

def sample (ω : ℝ) : ℝ := if ω ≤ 0 then -1 else 3
theorem sample_measurable : Measurable sample := by
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

-- Asymmetric, centered input: clipping really changes the mean. This law is
-- only a regression model; it is NOT asserted to satisfy the source exp-tail
-- assumption for every positive threshold.
theorem clipping_changes_mean :
    (∫ ω, sample ω ∂law) = 0 ∧ (∫ ω, realClip 1 (sample ω) ∂law) = -1 / 2 := by
  norm_num [integral_law, sample, realClip]

theorem centered_clip_restores_mean : (∫ ω, centeredClip law 1 sample ω ∂law) = 0 :=
  centeredClip_integral_zero law sample_measurable (by norm_num)

theorem centered_clipping_variance : (∫ ω, centeredClip law 1 sample ω ^ 2 ∂law) = 3 / 4 := by
  norm_num [centeredClip, integral_law, sample, realClip]

theorem centered_level_loss :
    (∫ ω, |centeredClip law 3 sample ω - centeredClip law 1 sample ω| ∂law) = 3 / 4 := by
  norm_num [centeredClip, integral_law, sample, realClip]

theorem bias_term_is_needed :
    |sample 0| = 1 ∧ |centeredClip law 1 sample 0| = 1 / 2 := by
  norm_num [centeredClip, integral_law, sample, realClip]

-- The strengthened comparison applies for every t, including arbitrarily
-- small values: its error has a genuine t² factor, without a lower cutoff.
theorem asymmetric_quadratic_comparison (t : ℝ) :
    |blockLogLaplace law (centeredClip law 1 sample) t| ≤
      (9 / 8) * t ^ 2 * Real.exp (|t| * (3 / 2)) := by
  have hb : ∀ᵐ ω ∂law, |centeredClip law 1 sample ω| ≤ 3 / 2 := by
    exact .of_forall fun ω => by
      by_cases hω : ω ≤ 0 <;> norm_num [centeredClip, integral_law, sample, realClip, hω]
  have h := centered_block_logLaplace_change_bound law
    (centeredClip_measurable law sample_measurable 1)
    (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))) hb
    (.of_forall fun _ => by norm_num) centered_clip_restores_mean (by simp) t
  have hz : blockLogLaplace law (fun _ : ℝ => (0 : ℝ)) t = 0 := by
    simp [blockLogLaplace, blockLaplace]
  rw [hz, sub_zero] at h
  norm_num [integral_law, centeredClip, realClip, sample] at h
  convert h using 1
  ring

-- Perfectly correlated summands: the cross terms must be retained. Their
-- variance is 27; adding only the individual variances would give 15.
theorem correlated_covariance_sum :
    (∑ i : Fin 2, ∑ j : Fin 2,
      cov[(![sample, fun ω => 2 * sample ω]) i,
        (![sample, fun ω => 2 * sample ω]) j; law]) = 27 := by
  let A : Fin 2 → ℝ → ℝ := ![sample, fun ω => 2 * sample ω]
  have h2 : ∀ i, MemLp (A i) 2 law := by
    intro i
    apply bounded_memLp law (M := 6)
    · fin_cases i
      · exact sample_measurable
      · exact sample_measurable.const_mul 2
    · exact .of_forall fun ω => by
        fin_cases i
        · change |sample ω| ≤ 6
          unfold sample
          split <;> norm_num
        · change |2 * sample ω| ≤ 6
          unfold sample
          split <;> norm_num
  have h := centered_sum_square_integral (μ := law) A h2
  change _ = (∑ i : Fin 2, ∑ j : Fin 2, cov[A i, A j; law]) at h
  rw [← h]
  norm_num [integral_law, Fin.sum_univ_two, A, sample]

theorem sparse_times_envelope (D : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (∑ i : Fin 3, Mixing.covarianceEnvelope D c r (( ![-7, 3, 20] : Fin 3 → ℤ) i - 3)) ≤
      ∑' k : ℤ, Mixing.covarianceEnvelope D c r k := by
  exact subset_covarianceEnvelope_le_tsum ![-7, 3, 20] (by decide) 3 D hc hr

#print axioms clipping_changes_mean
#print axioms centered_clip_restores_mean
#print axioms centered_clipping_variance
#print axioms centered_level_loss
#print axioms bias_term_is_needed
#print axioms asymmetric_quadratic_comparison
#print axioms correlated_covariance_sum
#print axioms sparse_times_envelope

example (X : ℝ → ℝ) : centeredClip law 0 X = 0 := by
  funext ω
  have hz (x : ℝ) : realClip 0 x = 0 := abs_nonpos_iff.mp (realClip_abs_le (by norm_num) x)
  simp [centeredClip, hz]

example (X : ℤ → ℝ → ℝ) (M : ℝ) (idx : Fin 0 → ℤ) (t : ℝ) :
    blockLogLaplace law (processBlock (centeredClippedProcess law X M) idx) t = 0 := by
  simp [blockLogLaplace, blockLaplace, processBlock]

end
end ClippingExample
