import PoetFormal.FactorRecoveryAsymptotic
import Mathlib.Tactic.FinCases

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal Matrix

#print axioms norm_add_four_le
#print axioms pca_factor_error_norm_components
#print axioms four_uniform_contribution_outer_tail
#print axioms pca_factor_uniform_error_outer_tail
#print axioms pca_factor_uniform_error_closed_source
#print axioms pcaFactorCoordinateMeanError_nonneg
#print axioms pcaFactorCoordinateMeanError_le
#print axioms pcaFactorMaxCoordinateMeanError_bounds
#print axioms pcaFactorMaxError_nonneg
#print axioms lt_pcaFactorMaxError_iff
#print axioms inverse_square_budget_exists
#print axioms isBigOInProbability_of_tunable_tail
#print axioms factor_mean_radius_le
#print axioms factor_uniform_radius_le
#print axioms factorUniformRate_eq
#print axioms FactorSourceParameters.spectralFailure_tendsto
#print axioms FactorSourceParameters.large_dimension_eventually
#print axioms FixedFactorSource.meanError_nonneg
#print axioms FixedFactorSource.maxError_nonneg
#print axioms FixedFactorSource.mean_error_tail
#print axioms FixedFactorSource.uniform_error_tail
#print axioms FixedFactorSource.mean_error_isBigO
#print axioms FixedFactorSource.max_coordinate_mean_error_isBigO
#print axioms FixedFactorSource.uniform_error_isBigO
#print axioms FixedFactorSource.uniform_error_isBigO_original_rate

-- Check the original uniform rate and the mean-square rate separately.
example : factorMeanRate 16 16 = 1 / 8 := by norm_num [factorMeanRate]
example : factorUniformRate 16 16 = 3 / 4 := by
  have h16 : Real.sqrt 16 = 4 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have h4 : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  norm_num [factorUniformRate, Real.sqrt_div, h16, h4]

-- Empty factor spaces have zero error, even with nonzero residual observations.
example {p T : ℕ} (B : Matrix (Fin p) (Fin 0) ℝ) (F : Matrix (Fin T) (Fin 0) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) :
    pcaFactorMaxError B F U (Nat.zero_le T) hT = 0 := by
  have hz t : pcaFactorErrorRow B F U (Nat.zero_le T) t = 0 := Subsingleton.elim _ _
  apply le_antisymm ?_ (pcaFactorMaxError_nonneg _ _ _ _ _)
  apply Finset.sup'_le
  intro t _
  simp only [hz, norm_zero, le_refl]

namespace UniformRecoveryExample
noncomputable section

-- Nonzero actual PCA error: absent true factors cannot be recovered from
-- a pure residual observation. This is an algebraic example, not a source model.
theorem nonzero_actual_max_error :
    pcaFactorMaxError (T := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (by omega) (by omega) = 1 := by
  have hq := pcaFactors_column_energy (1 : Matrix (Fin 1) (Fin 1) ℝ) (K := 1) (by omega) 0
  simp only [Fin.sum_univ_one, Nat.cast_one] at hq
  have hs : ‖pcaFactorErrorRow (T := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (by omega) 0‖ ^ 2 = 1 := by
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, pcaFactorErrorRow,
      Matrix.zero_mul, zero_add, Matrix.zero_apply, sub_zero] using hq
  have hn : ‖pcaFactorErrorRow (T := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (by omega) 0‖ = 1 := by
    nlinarith [norm_nonneg (pcaFactorErrorRow (T := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (by omega) 0)]
  apply le_antisymm
  · apply Finset.sup'_le
    intro t _
    fin_cases t
    exact hn.le
  · change 1 ≤ Finset.univ.sup' (observation_times_nonempty (by omega : 0 < 1))
      (fun t => ‖pcaFactorErrorRow (T := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (by omega) t‖)
    rw [← hn]
    exact Finset.le_sup'
      (fun t : Fin 1 => ‖pcaFactorErrorRow (T := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 (by omega) t‖)
      (Finset.mem_univ (0 : Fin 1))

#print axioms nonzero_actual_max_error

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩
def error (t : Fin 2) (ω : ℝ) : ℝ := (t.val + 1 : ℝ) * ω

-- Both times depend on the same Bernoulli variable. The already-uniform
-- contribution event has probability 1/2; assembly adds no factor T=2.
theorem correlated_uniform_event : law.real {ω | ∃ t, 1 < error t ω} = 1 / 2 := by
  have h0 : ¬ ∃ t, 1 < error t 0 := by simp [error]
  have h1 : ∃ t, 1 < error t 1 := ⟨1, by norm_num [error]⟩
  norm_num [measureReal_def, law, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply,
    Set.indicator, h0, h1, error]

theorem correlated_uniform_assembly : law.real {ω | ∃ t, 1 < error t ω} ≤ 1 / 2 := by
  have h := four_uniform_contribution_outer_tail law (∅ : Set ℝ) error
    (fun _ _ => 0) error (fun _ _ => 0) (fun _ _ => 0)
    (scale := 1) (a := 0) (b := 1) (c := 0) (d := 0)
    (qz := 1 / 2) (qe := 0) (qx := 0) (by norm_num) (fun _ _ => le_rfl)
    (fun _ _ _ => by simp) (by rw [correlated_uniform_event]) (by simp) (by simp)
  simpa using h

#print axioms correlated_uniform_event
#print axioms correlated_uniform_assembly

end
end UniformRecoveryExample
