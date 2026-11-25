import PoetFormal.FactorFluctuation

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal

#print axioms residualZeta_fourth_moment
#print axioms pcaFactors_column_energy
#print axioms normalized_weighted_average_sq_le
#print axioms pcaWeightedColumn_norm_sq_le
#print axioms pca_residual_fluctuation_tail

namespace FluctuationExample
noncomputable section

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure law := ⟨by
  norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem integrable_law (f : ℝ → ℝ) : Integrable f law := by
  apply Integrable.smul_measure
  · exact (integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness))
  · norm_num

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

-- Both times share exactly the same Bernoulli observation. Dependence is perfect.
def U (ω : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => ω

theorem centered_gram (s t : Fin 2) (ω : ℝ) :
    residualGramFluctuation law U s t ω = ω ^ 2 - 1 / 2 := by
  simp only [residualGramFluctuation, U, Matrix.of_apply, Fin.sum_univ_one]
  rw [integral_law]
  ring

theorem raw_fourth_moment (s t : Fin 2) :
    (∫ ω, (residualGramFluctuation law U s t ω / Real.sqrt 1) ^ 4 ∂law) = 1 / 16 := by
  rw [integral_law]
  norm_num [centered_gram]

/-- Full primitive model -> actual data-dependent PCA -> uniform tail.
All moment and integrability assumptions are discharged for this law. -/
theorem same_data_pca_tail :
    law.real {ω | ∃ t, Real.sqrt ((1 : ℝ) * (1 * Real.sqrt 2 / 1)) <
      ‖pcaWeightedColumn (U ω) (K := 1) (by omega)
        (fun s => residualZeta law U s t ω)‖} ≤ 1 / 16 := by
  have h := pca_residual_fluctuation_tail law U U (by omega) (by omega)
    (K := 1) (by omega) (C := 1) (by norm_num)
    (fun s t => integrable_law _) (M := 1 / 16)
    (fun s t => by simpa only [Nat.cast_one] using (raw_fourth_moment s t).le)
  norm_num at h ⊢
  exact h

end
end FluctuationExample

#print axioms FluctuationExample.same_data_pca_tail
