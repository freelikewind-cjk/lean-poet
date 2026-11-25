import PoetFormal.SelectedThresholdedCovariance
import Mathlib.Tactic.FinCases

open MeasureTheory PoetFormal
open scoped Matrix BigOperators ENNReal

#print axioms FactorSourceParameters.residualFourth_nonneg
#print axioms FixedFactorSource.residual_fourth_moment
#print axioms FixedFactorSource.residual_product_memLp_two
#print axioms FixedFactorSource.residual_product_variance_eq
#print axioms FixedFactorSource.residual_product_variance_bounds
#print axioms FixedFactorSource.residualFourthError_eq
#print axioms FixedFactorSource.residual_sample_fourth_bound
#print axioms FixedFactorSource.residual_fourth_products_uniform_isBigO
#print axioms FixedFactorSource.residual_fourth_error_tendsto_zero
#print axioms empiricalProductVariance_nonneg
#print axioms empiricalProductVariance_eq
#print axioms three_sum_fourth_bound
#print axioms product_square_perturbation
#print axioms empirical_fourth_product_perturbation
#print axioms square_error_of_bounded_target
#print axioms FixedFactorSource.selectedProductVariance_nonneg
#print axioms FixedFactorSource.selected_product_variance_error_bound
#print axioms FixedFactorSource.selected_product_variance_error_tail
#print axioms residualSampleCovariance_measurable
#print axioms empiricalProductVariance_measurable
#print axioms FixedFactorSource.selectedProductVariance_measurable
#print axioms FixedFactorSource.selectedProductVarianceError_measurable
#print axioms FixedFactorSource.selected_product_variance_error_event_measurable
#print axioms FixedFactorSource.selected_product_variance_band_measurable
#print axioms FixedFactorSource.selected_product_variance_error_tendsto_zero
#print axioms FixedFactorSource.selected_product_variance_band_failure_tendsto_zero
#print axioms FixedFactorSource.selected_product_variance_band_probability_tendsto_one
#print axioms sqrt_band_of_variance_band
#print axioms FixedFactorSource.selectedAdaptiveThreshold_nonneg
#print axioms FixedFactorSource.selectedAdaptiveThreshold_measurable
#print axioms FixedFactorSource.selected_adaptive_threshold_band
#print axioms FixedFactorSource.selected_adaptive_threshold_band_measurable
#print axioms FixedFactorSource.selected_product_standard_deviation_band_measurable
#print axioms FixedFactorSource.selected_product_standard_deviation_A2
#print axioms FixedFactorSource.selected_adaptive_threshold_band_probability_tendsto_one
#print axioms offDiagonalThreshold_diagonal
#print axioms offDiagonalThreshold_symmetric
#print axioms offDiagonalThreshold_margin_entry_bound
#print axioms offDiagonalThreshold_margin_opNorm_bound
#print axioms residualSampleCovariance_symmetric
#print axioms empiricalProductVariance_symmetric
#print axioms offDiagonalThreshold_measurable
#print axioms hardThreshold_measurable
#print axioms FixedFactorSource.selectedThresholdedResidualCovariance_diagonal
#print axioms FixedFactorSource.selectedThresholdedResidualCovariance_measurable
#print axioms FixedFactorSource.selectedAdaptiveThreshold_symmetric
#print axioms FixedFactorSource.selected_thresholded_covariance_opNorm_on_events

namespace ProductVarianceExample
noncomputable section

def U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
def V : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 3, 5]

-- The divisor is T, not T-1. Off-diagonal products also have nonzero means.
theorem empirical_variance_matrix :
    Matrix.of (empiricalProductVariance U) =
      (!![9 / 4, 25 / 4; 25 / 4, 49 / 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [Matrix.of_apply,empiricalProductVariance_eq U (by decide),
    residualSampleCovariance_entry,empiricalMoment,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [U]

theorem signed_products :
    empiricalProductVariance (!![1, -2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 121 / 4 := by
  rw [empiricalProductVariance_eq _ (by decide)]
  norm_num [residualSampleCovariance_entry,empiricalMoment,Fin.sum_univ_two]

theorem empty_window {p : ℕ} (A : Matrix (Fin p) (Fin 0) ℝ) (i j : Fin p) :
    empiricalProductVariance A i j = 0 := by simp [empiricalProductVariance]

theorem singleton_window {p : ℕ} (A : Matrix (Fin p) (Fin 1) ℝ) (i j : Fin p) :
    empiricalProductVariance A i j = 0 := by
  simp [empiricalProductVariance,residualSampleCovariance_entry,empiricalMoment]

theorem actual_fourth_product_perturbation (i j : Fin 2) :
    |(∑ t : Fin 2, V i t ^ 2 * V j t ^ 2) / 2 -
      (∑ t : Fin 2, U i t ^ 2 * U j t ^ 2) / 2| ≤ 27 * 1 * (1 + 2 * 169) := by
  apply empirical_fourth_product_perturbation U V (by decide) (by norm_num) (by norm_num)
  · intro a t
    fin_cases a <;> fin_cases t <;> norm_num [U,V]
  · intro a
    fin_cases a <;> norm_num [U,Fin.sum_univ_two]

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by
  norm_num [law,← two_mul,ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law,integral_smul_measure,integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac,smul_eq_mul]
  norm_num
  ring

theorem nondegenerate_population_product_variance :
    ProbabilityTheory.variance (fun ω : ℝ => ω * ω) law = 1 / 4 := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop)]
  rw [integral_law,integral_law]
  norm_num

-- Nonconstant residuals alone do not imply the primitive variance lower bound.
theorem signs_have_degenerate_diagonal_product :
    ProbabilityTheory.variance (fun ω : ℝ => (1 - 2 * ω) * (1 - 2 * ω)) law = 0 := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop)]
  rw [integral_law,integral_law]
  norm_num

theorem standard_deviation_bounds :
    (2 : ℝ) ≤ Real.sqrt 9 ∧ Real.sqrt 9 ≤ 3 := by
  have h := sqrt_band_of_variance_band (x := 9) (v := 8) (J := 4) (by norm_num)
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have h9 : Real.sqrt (9 : ℝ) = 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  simpa only [show (8 : ℝ) / 2 = 4 by norm_num,show (2 : ℝ) * 4 + 1 = 9 by norm_num,h4,h9] using h

theorem diagonal_retained_and_threshold_equality_removed :
    offDiagonalThreshold hardThreshold (Matrix.of fun _ _ => (1 / 2 : ℝ))
      (!![1 / 4, 1 / 2; 1 / 2, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1 / 4, 0; 0, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [offDiagonalThreshold,hardThreshold]

open scoped Matrix.Norms.L2Operator in
theorem actual_off_diagonal_operator_bound :
    ‖offDiagonalThreshold hardThreshold (Matrix.of fun _ _ => (1 / 2 : ℝ))
      (!![11 / 10, 1 / 5; 1 / 5, 11 / 10] : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ ≤
      3 * ((1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) * 1) := by
  apply offDiagonalThreshold_margin_opNorm_bound hardThreshold_rule _ _ _
  · intro i j
    simp [Matrix.one_apply,eq_comm]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i j
    rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro i j
    norm_num
  · intro i j
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  · intro i
    simp
    norm_num
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two,Matrix.one_apply,Real.zero_rpow]

end
end ProductVarianceExample

#print axioms ProductVarianceExample.empirical_variance_matrix
#print axioms ProductVarianceExample.signed_products
#print axioms ProductVarianceExample.empty_window
#print axioms ProductVarianceExample.singleton_window
#print axioms ProductVarianceExample.actual_fourth_product_perturbation
#print axioms ProductVarianceExample.nondegenerate_population_product_variance
#print axioms ProductVarianceExample.signs_have_degenerate_diagonal_product
#print axioms ProductVarianceExample.standard_deviation_bounds
#print axioms ProductVarianceExample.diagonal_retained_and_threshold_equality_removed
#print axioms ProductVarianceExample.actual_off_diagonal_operator_bound
