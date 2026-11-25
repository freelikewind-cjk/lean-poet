import PoetFormal.FactorSelectionTail
import PoetFormal.FactorSelectionPenalty
import PoetFormal.FactorSelectionUnderfit
import Mathlib.Tactic.FinCases

open PoetFormal
open scoped Matrix BigOperators
namespace FactorSelectionExample
noncomputable section

theorem tied_score_smallest : leastScoreMin (fun _ : Fin 4 => (7 : ℝ)) = 0 := by
  apply le_antisymm _ (Fin.zero_le _)
  exact leastScoreMin_le_of_min _ 0 (fun _ => le_rfl)

theorem zero_data_smallest {p T M : ℕ} (hM : M ≤ T) (g : ℝ) :
    pcaSelectedCount (0 : Matrix (Fin p) (Fin T) ℝ) hM g = 0 := by
  apply le_antisymm _ (Fin.zero_le _)
  apply leastScoreMin_le_of_min
  intro j
  have hz (k : ℕ) (hk : k ≤ T) : pcaResidualLoss (0 : Matrix (Fin p) (Fin T) ℝ) hk = 0 := by
    have hr : pcaResidual (0 : Matrix (Fin p) (Fin T) ℝ) hk = 0 := by
      simp only [pcaResidual, pcaLoadings, Matrix.zero_mul, smul_zero, sub_self]
    rw [pcaResidualLoss, hr, matrixFrobenius_sq]
    simp [matrixEntrySquareSum]
  simp only [pcaSelectionScore, hz, zero_mul, le_refl]

def Y : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 3

theorem scalar_losses : pcaResidualLoss Y (by decide : 0 ≤ 1) = 9 ∧
    pcaResidualLoss Y (by decide : 1 ≤ 1) = 0 := by
  have hq := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ => A 0 0)
    (pcaFactors_gram Y (by decide : 1 ≤ 1))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.smul_apply, smul_eq_mul, Nat.cast_one, Matrix.one_apply_eq, mul_one] at hq
  have hr : pcaResidual Y (by decide : 1 ≤ 1) = 0 := by
    ext i t
    fin_cases i
    fin_cases t
    simp only [pcaResidual, pcaLoadings, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Fin.sum_univ_one,
      Nat.cast_one, inv_one, one_mul, Matrix.zero_apply, Y]
    change 3 - 3 * pcaFactors Y (by decide : 1 ≤ 1) 0 0 *
      pcaFactors Y (by decide : 1 ≤ 1) 0 0 = 0
    nlinarith
  constructor
  · norm_num [pcaResidualLoss, matrixFrobenius_sq, matrixEntrySquareSum,
      pcaResidual, Matrix.mul_apply, Y]
  · simp [pcaResidualLoss, hr, matrixFrobenius_sq, matrixEntrySquareSum]

/-- A zero residual is selected for every finite penalty; log 0 = 0 would
give the wrong answer for large positive penalties. -/
theorem scalar_selected_one (g : ℝ) : pcaSelectedCount Y (by decide : 1 ≤ 1) g = 1 := by
  apply leastScoreMin_eq_of_strict
  intro j hj
  fin_cases j
  · simp only [pcaSelectionScore]
    norm_num only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    rw [scalar_losses.1, scalar_losses.2]
    norm_num
  · exact (hj rfl).elim

def losses : Fin 3 → ℝ := ![4, 1, 9 / 10]

/-- Both underfit and overfit candidates are present, and all losses positive. -/
theorem positive_loss_selects_middle :
    leastScoreMin (fun j => losses j * Real.exp ((j : ℝ) * (1 / 4))) = 1 := by
  apply leastScoreMin_eq_of_loss_gaps losses 1
    (v := 9 / 10) (V := 4) (d := 3) (b := 1 / 10)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro j; fin_cases j <;> norm_num [losses]
  · intro j; fin_cases j <;> norm_num [losses]
  · intro j hj; fin_cases j <;> norm_num [losses] at *
  · intro j hj; fin_cases j <;> norm_num [losses] at *
  · norm_num
  · norm_num

theorem zero_penalty_overfits : leastScoreMin losses = 2 := by
  apply leastScoreMin_eq_of_strict
  intro j hj
  fin_cases j <;> norm_num [losses] at *

theorem balanced_small_penalty : poetPenaltyIC1 2 2 = 0 ∧
    poetPenaltyIC2 2 2 = Real.log 2 := by
  norm_num [poetPenaltyIC1, poetPenaltyIC2]

theorem unequal_penalties :
    poetPenaltyIC1 100 10000 = (101 / 10000 : ℝ) * Real.log (10000 / 101) ∧
    poetPenaltyIC2 100 10000 = (101 / 10000 : ℝ) * Real.log 100 := by
  norm_num [poetPenaltyIC1, poetPenaltyIC2]

theorem actual_underfit_gap :
    (9 : ℝ) ≤ pcaResidualLoss Y (by decide : 0 ≤ 1) -
      pcaResidualLoss Y (by decide : 1 ≤ 1) := by
  have hs := pcaResidualLoss_step (K := 0) Y (by decide : 1 ≤ 1) (by decide)
  rw [scalar_losses.1, scalar_losses.2] at hs
  have he : timeEigenvalues Y 0 = 9 := by simpa using hs.symm
  apply pcaResidualLoss_underfit_gap Y (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i
  simp [pcaEigenvalues, he]

theorem empty_underfit_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {p T : ℕ}
    (Y : Ω → Matrix (Fin p) (Fin T) ℝ) (d : ℝ) :
    μ.real {ω | ∃ j : Fin 0,
      pcaResidualLoss (Y ω) ((Nat.le_of_lt j.isLt).trans (Nat.zero_le T)) -
        pcaResidualLoss (Y ω) (Nat.zero_le T) < d} = 0 := by
  simp

end
end FactorSelectionExample

#print axioms PoetFormal.leastScoreMin_le
#print axioms PoetFormal.leastScoreMin_le_of_min
#print axioms PoetFormal.leastScoreMin_eq_of_strict
#print axioms PoetFormal.pcaResidualLoss_nonneg
#print axioms PoetFormal.pcaResidualLoss_eq_energy_sub
#print axioms PoetFormal.pcaSelectedCount_le
#print axioms PoetFormal.pcaSelectionScore_exp_log
#print axioms PoetFormal.pcaSelectedCount_log_min
#print axioms PoetFormal.pcaResidualLoss_step
#print axioms PoetFormal.pcaResidualLoss_step_le
#print axioms PoetFormal.pcaSelectedCount_zero_loss
#print axioms PoetFormal.log_difference_le_relative
#print axioms PoetFormal.log_underfit_gap
#print axioms PoetFormal.log_overfit_gain
#print axioms PoetFormal.leastScoreMin_eq_of_loss_gaps
#print axioms PoetFormal.pcaSelectedCount_eq_of_loss_gaps
#print axioms PoetFormal.pcaSelectedCount_error_tail
#print axioms PoetFormal.harmonic_dimension_bounds
#print axioms PoetFormal.poet_penalty_bounds
#print axioms PoetFormal.poet_penalties_asymptotic
#print axioms FactorSelectionExample.tied_score_smallest
#print axioms FactorSelectionExample.zero_data_smallest
#print axioms FactorSelectionExample.scalar_losses
#print axioms FactorSelectionExample.scalar_selected_one
#print axioms FactorSelectionExample.positive_loss_selects_middle
#print axioms FactorSelectionExample.zero_penalty_overfits
#print axioms FactorSelectionExample.balanced_small_penalty
#print axioms FactorSelectionExample.unequal_penalties
#print axioms PoetFormal.pcaResidualLoss_antitone
#print axioms PoetFormal.pcaResidualLoss_underfit_gap
#print axioms PoetFormal.FixedFactorSource.selection_spectrum_tail
#print axioms PoetFormal.FixedFactorSource.selection_underfit_loss_tail
#print axioms PoetFormal.FixedFactorSource.selection_underfit_loss_tendsto
#print axioms FactorSelectionExample.actual_underfit_gap
#print axioms FactorSelectionExample.empty_underfit_event
