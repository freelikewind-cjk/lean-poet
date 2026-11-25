import PoetFormal.SelectedCommonComponent
import Mathlib.Tactic.FinCases

open PoetFormal MeasureTheory Filter
open scoped Matrix BigOperators Topology

#print axioms FixedFactorSource.factor_maximum_tail
#print axioms FixedFactorSource.factor_maximum_log_tail
#print axioms FixedFactorSource.factor_maximum_isBigO
#print axioms alignment_entry_le_two
#print axioms pca_common_error_four_terms
#print axioms pca_common_entry_error_bound
#print axioms commonComponentRate_nonneg
#print axioms factorMaximumRate_eventually_le_power
#print axioms common_component_rate_comparisons
#print axioms common_component_radius_rate_bound
#print axioms FixedFactorSource.commonError_eq_reconstruction
#print axioms FixedFactorSource.factor_error_entry_le_max
#print axioms FixedFactorSource.common_entry_error_of_source
#print axioms FixedFactorSource.common_entry_error_tail
#print axioms FixedFactorSource.common_entries_isBigO
#print axioms common_log_rate_tendsto_zero
#print axioms factor_quarter_rate_tendsto_zero
#print axioms commonComponentRate_tendsto_zero
#print axioms uniformEntryBigO_transfer
#print axioms uniformEntryBigO_tendsto_zero
#print axioms FixedFactorSource.selectedCommonError_eq_reconstruction
#print axioms FixedFactorSource.selectedCommonError_eq
#print axioms FixedFactorSource.selectedCommonError_measurable
#print axioms FixedFactorSource.selected_common_tail_event_measurable
#print axioms FixedFactorSource.selected_common_entries_isBigO
#print axioms FixedFactorSource.selected_residual_entries_tendsto_zero
#print axioms FixedFactorSource.selected_residual_C11
#print axioms FixedFactorSource.selected_joint_recovery_original_rates
#print axioms FixedFactorSource.selected_residual_rows_mean_square_isBigO
#print axioms FixedFactorSource.selected_count_correct_probability_tendsto_one

namespace CommonComponentExample
noncomputable section

def R : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 0; 0, 1 / 2]

theorem nonorthogonal_gram_defect : matrixFrobenius (Rᵀ * R - 1) = 15 / 16 := by
  unfold matrixFrobenius
  apply (Real.sqrt_eq_iff_eq_sq (by unfold matrixEntrySquareSum; positivity) (by norm_num)).mpr
  norm_num [R,matrixEntrySquareSum,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.sub_apply,Matrix.transpose_apply,Matrix.one_apply]

theorem nonorthogonal_entry_control : |R 0 0| ≤ 2 :=
  alignment_entry_le_two R (by rw [nonorthogonal_gram_defect]; norm_num) 0 0

/-- The actual one-column PCA fit has reconstruction error 2, irrespective
of the sign selected for the eigenvector. -/
theorem scalar_actual_reconstruction_error :
    ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) -
      pcaResidual (!![3] : Matrix (Fin 1) (Fin 1) ℝ) (by decide : 1 ≤ 1)) 0 0 = 2 := by
  let Y : Matrix (Fin 1) (Fin 1) ℝ := !![3]
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (by decide : 1 ≤ 1))
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one,
    Matrix.smul_apply,smul_eq_mul,Nat.cast_one,Matrix.one_apply_eq,mul_one] at hq
  change ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) - pcaResidual Y (by decide : 1 ≤ 1)) 0 0 = 2
  simp only [pcaResidual,pcaLoadings,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul,Fin.sum_univ_one,Nat.cast_one,inv_one,one_mul]
  change 2 - (3 - 3 * pcaFactors Y (by decide : 1 ≤ 1) 0 0 * pcaFactors Y (by decide : 1 ≤ 1) 0 0) = 2
  nlinarith only [hq]

/-- If the chosen dimension is zero while the true common component is one,
the error remains minus one. Wrong-count errors are not erased. -/
theorem wrong_zero_count_error_retained (g : ℝ) :
    ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) -
      selectedPcaResidual (!![3] : Matrix (Fin 1) (Fin 1) ℝ) (by decide : 0 ≤ 1) g) 0 0 = -1 := by
  have hc : (pcaSelectedCount (!![3] : Matrix (Fin 1) (Fin 1) ℝ) (by decide : 0 ≤ 1) g : ℕ) = 0 :=
    Nat.eq_zero_of_le_zero (pcaSelectedCount_le _ _ _)
  rw [selectedPcaResidual_eq_of_count _ _ _ (by decide : 0 ≤ 1) hc]
  norm_num [pcaResidual,Matrix.mul_apply]

theorem zero_candidate_residual {p T : ℕ} (U : Matrix (Fin p) (Fin T) ℝ) (g : ℝ) :
    U - selectedPcaResidual U (Nat.zero_le T) g = 0 := by
  have hc : (pcaSelectedCount U (Nat.zero_le T) g : ℕ) = 0 :=
    Nat.eq_zero_of_le_zero (pcaSelectedCount_le _ _ _)
  rw [selectedPcaResidual_eq_of_count _ _ _ (Nat.zero_le T) hc]
  simp [pcaResidual]

theorem quarter_sixteen : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
  norm_num

/-- At T=p^2, the second Corollary 3.1 rate term does not become small. -/
theorem quadratic_boundary_rate : (16 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (4 : ℝ) = 1 := by
  rw [quarter_sixteen]
  rw [show Real.sqrt (4 : ℝ) = 2 from
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  norm_num

theorem reconstruction_rate_value : commonComponentRate 16 16 1 =
    Real.log 16 * Real.sqrt (Real.log 16 / 16) + 1 / 2 := by
  have h16 : Real.sqrt (16 : ℝ) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [commonComponentRate,factorMaximumRate,quarter_sixteen,h16]

theorem empty_factor_radius (C l e a f : ℝ) : commonComponentRadius 0 C l e a f = 0 := by
  simp [commonComponentRadius]

end
end CommonComponentExample

#print axioms CommonComponentExample.nonorthogonal_gram_defect
#print axioms CommonComponentExample.nonorthogonal_entry_control
#print axioms CommonComponentExample.scalar_actual_reconstruction_error
#print axioms CommonComponentExample.wrong_zero_count_error_retained
#print axioms CommonComponentExample.zero_candidate_residual
#print axioms CommonComponentExample.quarter_sixteen
#print axioms CommonComponentExample.quadratic_boundary_rate
#print axioms CommonComponentExample.reconstruction_rate_value
#print axioms CommonComponentExample.empty_factor_radius
