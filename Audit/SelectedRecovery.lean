import PoetFormal.SelectionMeasurable
import Mathlib.Tactic.FinCases

open MeasureTheory Filter PoetFormal
open scoped Matrix BigOperators Topology ENNReal

#print axioms selectedPcaResidual_eq
#print axioms selectedPcaResidual_eq_of_count
#print axioms pcaRectangularAlignment_true_count
#print axioms selectedFactorMaxError_nonneg
#print axioms selectedLoadingMaxError_nonneg
#print axioms selectedFactorMaxError_eq_of_count
#print axioms selectedLoadingMaxError_eq_of_count
#print axioms event_transfer_bound
#print axioms isBigOInProbability_transfer
#print axioms uniform_tail_transfer
#print axioms FixedFactorSource.selectedFactorError_eq
#print axioms FixedFactorSource.selectedLoadingError_eq
#print axioms FixedFactorSource.selectedResidualRowError_eq
#print axioms FixedFactorSource.selected_joint_recovery_original_rates
#print axioms FixedFactorSource.selected_residual_rows_mean_square_isBigO
#print axioms timeEigenvalues_dist_le
#print axioms timeGram_continuous
#print axioms timeEigenvalues_continuous
#print axioms pcaResidualLoss_continuous
#print axioms leastScoreMin_eq_iff
#print axioms leastScoreMin_measurable
#print axioms pcaSelectedCount_measurable
#print axioms FixedFactorSource.observed_measurable
#print axioms FixedFactorSource.selectedCount_measurable
#print axioms FixedFactorSource.selection_error_measurableSet
#print axioms FixedFactorSource.selected_count_correct_probability_tendsto_one

namespace SelectedRecoveryExample
noncomputable section

theorem changing_minimum (x : ℝ) :
    leastScoreMin (![x,0] : Fin 2 → ℝ) = if x ≤ 0 then 0 else 1 := by
  split_ifs with h
  · apply (leastScoreMin_eq_iff _ 0).mpr
    constructor
    · intro j; fin_cases j <;> simp [h]
    · intro j hj; exact (not_lt_of_ge (Fin.zero_le j) hj).elim
  · apply (leastScoreMin_eq_iff _ 1).mpr
    constructor
    · intro j; fin_cases j <;> simp [le_of_lt (lt_of_not_ge h)]
    · intro j hj; fin_cases j
      · simpa using lt_of_not_ge h
      · exact (lt_irrefl _ hj).elim

theorem changing_minimum_measurable : Measurable (fun x : ℝ => leastScoreMin (![x,0] : Fin 2 → ℝ)) := by
  apply leastScoreMin_measurable
  intro k
  fin_cases k
  · exact measurable_id
  · exact measurable_const

def Y : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 3
def emptyB : Matrix (Fin 1) (Fin 0) ℝ := 0
def emptyF : Matrix (Fin 1) (Fin 0) ℝ := 0

theorem scalar_factor_normalized : (pcaFactors Y (by decide : 1 ≤ 1) 0 0) ^ 2 = 1 := by
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0) (pcaFactors_gram Y (by decide : 1 ≤ 1))
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one,Matrix.smul_apply,
    smul_eq_mul,Nat.cast_one,Matrix.one_apply_eq,one_mul,← pow_two,one_pow] using h

theorem scalar_selected_one (g : ℝ) : pcaSelectedCount Y (by decide : 1 ≤ 1) g = 1 := by
  have hr : pcaResidual Y (by decide : 1 ≤ 1) = 0 := by
    ext i t
    fin_cases i
    fin_cases t
    simp only [pcaResidual,pcaLoadings,Matrix.sub_apply,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.transpose_apply,Fin.sum_univ_one,Nat.cast_one,inv_one,one_mul,Matrix.zero_apply,Y]
    change 3 - 3 * pcaFactors Y (by decide : 1 ≤ 1) 0 0 * pcaFactors Y (by decide : 1 ≤ 1) 0 0 = 0
    nlinarith only [scalar_factor_normalized]
  have hzero : pcaResidualLoss Y (by decide : 1 ≤ 1) = 0 := by
    simp [pcaResidualLoss,hr,matrixFrobenius_sq,matrixEntrySquareSum]
  have hnone : pcaResidualLoss Y (by decide : 0 ≤ 1) = 9 := by
    norm_num [pcaResidualLoss,matrixFrobenius_sq,matrixEntrySquareSum,pcaResidual,Matrix.mul_apply,Y]
  apply leastScoreMin_eq_of_strict
  intro j hj
  fin_cases j
  · simp only [pcaSelectionScore]
    norm_num only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one]
    rw [hzero,hnone]
    norm_num
  · exact (hj rfl).elim

/-- Here the true dimension is zero and the selected dimension is one.
The actual selected-factor error remains one, rather than being suppressed. -/
theorem wrong_dimension_error_retained (g : ℝ) :
    selectedFactorMaxError emptyB emptyF Y (by decide : 1 ≤ 1) g (by decide) = 1 := by
  have hY : emptyB * emptyFᵀ + Y = Y := by simp [emptyB,emptyF]
  unfold selectedFactorMaxError
  simp only [hY,scalar_selected_one,Fin.val_one]
  unfold pcaFactorMaxErrorAt
  have hR : emptyF * pcaRectangularAlignment emptyB emptyF Y (by decide : 1 ≤ 1) = 0 := by simp [emptyF]
  simp only [hY,hR,sub_zero,Finset.univ_unique,Fin.default_eq_zero,Finset.sup'_singleton]
  have hnorm := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (pcaFactors Y (by decide : 1 ≤ 1) 0))
  simp only [Fin.sum_univ_one] at hnorm
  change ‖WithLp.toLp 2 (pcaFactors Y (by decide : 1 ≤ 1) 0)‖ ^ 2 = _ at hnorm
  have hn := norm_nonneg (WithLp.toLp 2 (pcaFactors Y (by decide : 1 ≤ 1) 0))
  nlinarith only [hnorm,scalar_factor_normalized,hn]

theorem actual_selected_normalization {p T M : ℕ} (A : Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T) (g : ℝ) :
    (selectedPcaFactors A hM g)ᵀ * selectedPcaFactors A hM g =
      (T : ℝ) • (1 : Matrix (Fin (pcaSelectedCount A hM g : ℕ)) (Fin (pcaSelectedCount A hM g : ℕ)) ℝ) :=
  pcaFactors_gram _ _

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by norm_num [law,← two_mul,ENNReal.mul_inv_cancel]⟩

/-- The exceptional event really costs probability 1/2 in this two-point law. -/
theorem exceptional_event_cost : law.real {x : ℝ | x = 0} = 1 / 2 := by
  norm_num [measureReal_def,law,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply,
    measurableSet_singleton]

theorem transfer_keeps_exception :
    law.real {x : ℝ | (1 / 2 : ℝ) < (if x = 0 then 1 else 0)} ≤ 1 / 2 := by
  have h := event_transfer_bound law {x : ℝ | x = 0}
    (fun x => (1 / 2 : ℝ) < (if x = 0 then 1 else 0)) (fun _ => (1 / 2 : ℝ) < 0)
    (fun x hx hbad => by simp only [Set.mem_ofPred_eq] at hx; simpa [hx] using hbad)
  simpa only [exceptional_event_cost,show ¬ ((1 / 2 : ℝ) < 0) by norm_num,
    Set.ofPred_false,measureReal_empty,add_zero] using h

end
end SelectedRecoveryExample

#print axioms SelectedRecoveryExample.changing_minimum
#print axioms SelectedRecoveryExample.changing_minimum_measurable
#print axioms SelectedRecoveryExample.scalar_factor_normalized
#print axioms SelectedRecoveryExample.scalar_selected_one
#print axioms SelectedRecoveryExample.wrong_dimension_error_retained
#print axioms SelectedRecoveryExample.actual_selected_normalization
#print axioms SelectedRecoveryExample.exceptional_event_cost
#print axioms SelectedRecoveryExample.transfer_keeps_exception
