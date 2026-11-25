import PoetFormal.SelectionNoUnderfit
import Mathlib.Tactic.FinCases

open PoetFormal
open scoped Matrix BigOperators
namespace SelectionNoUnderfitExample
noncomputable section

def Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; 2, 4]

theorem actual_total_energy : pcaResidualLoss Y (by decide : 0 ≤ 2) = 15 / 2 := by
  rw [pcaResidualLoss_zero_factors, matrixFrobenius_sq]
  norm_num [matrixEntrySquareSum, Y, Fin.sum_univ_two]

theorem all_fitted_losses_bounded {k : ℕ} (hk : k ≤ 2) : pcaResidualLoss Y hk ≤ 10 := by
  apply pcaResidualLoss_le_row_energy Y (by decide) (by decide) hk
  intro i
  fin_cases i <;> norm_num [rowMeanEnergy, Y, Fin.sum_univ_two]

/-- No positive loss floor is needed, even for arbitrarily large penalties. -/
theorem zero_true_loss_no_underfit (g : ℝ) (hg : 0 ≤ g) :
    (1 : Fin 3) ≤ leastScoreMin (fun j : Fin 3 => (![5, 0, 0] j : ℝ) * Real.exp ((j : ℝ) * g)) := by
  apply le_leastScoreMin_of_underfit_loss (fun j : Fin 3 => (![5, 0, 0] j : ℝ)) 1
    (V := 0) (d := 5)
  · intro j; fin_cases j <;> norm_num
  · exact hg
  · norm_num
  · intro j hj; fin_cases j <;> norm_num at *
  · simp

/-- One-sided consistency must not be mistaken for exact count consistency. -/
theorem no_underfit_can_still_overfit :
    let loss : Fin 3 → ℝ := ![4, 1, 9 / 10]
    (1 : Fin 3) ≤ leastScoreMin loss ∧ leastScoreMin loss = 2 := by
  intro loss
  constructor
  · have h := le_leastScoreMin_of_underfit_loss loss 1 (V := 1) (d := 3) (g := 0)
      (by intro j; fin_cases j <;> norm_num [loss]) (by norm_num) (by norm_num [loss])
      (by intro j hj; fin_cases j <;> norm_num [loss] at *) (by norm_num)
    simpa only [mul_zero, Real.exp_zero, mul_one] using h
  · apply leastScoreMin_eq_of_strict
    intro j hj
    fin_cases j <;> norm_num [loss] at *

end
end SelectionNoUnderfitExample

#print axioms PoetFormal.pcaResidualLoss_zero_factors
#print axioms PoetFormal.pcaResidualLoss_le_row_energy
#print axioms PoetFormal.FixedFactorSource.selection_loss_upper_of_source
#print axioms PoetFormal.FixedFactorSource.selection_total_loss_tail
#print axioms PoetFormal.FixedFactorSource.selection_total_loss_tail_tendsto
#print axioms PoetFormal.le_leastScoreMin_of_underfit_loss
#print axioms PoetFormal.FixedFactorSource.selection_underfit_count_tail
#print axioms PoetFormal.FixedFactorSource.selection_underfit_count_tendsto
#print axioms PoetFormal.FixedFactorSource.selection_underfit_original_IC_tendsto
#print axioms SelectionNoUnderfitExample.actual_total_energy
#print axioms SelectionNoUnderfitExample.all_fitted_losses_bounded
#print axioms SelectionNoUnderfitExample.zero_true_loss_no_underfit
#print axioms SelectionNoUnderfitExample.no_underfit_can_still_overfit
