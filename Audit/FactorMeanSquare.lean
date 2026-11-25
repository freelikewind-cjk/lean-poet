import PoetFormal.FactorMeanSquareSource

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal

#print axioms finite_square_average_tail
#print axioms pca_mean_square_le_grid
#print axioms pca_residual_mean_square_tail
#print axioms pca_cross_mean_square_le
#print axioms pca_cross_eta_mean_square_tail
#print axioms pca_cross_xi_mean_square_tail
#print axioms pca_mean_square_le_of_columns
#print axioms pca_coordinate_mean_square_le
#print axioms pca_temporal_mean_square_of_source
#print axioms pca_factor_cross_mean_square_tails_of_source

namespace MeanSquareExample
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

-- Every observation in the array is the same Bernoulli variable. The actual
-- PCA estimate therefore depends on exactly the noise being bounded.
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

theorem same_data_pca_mean_square :
    law.real {ω | 1 < pcaMeanSquare (U ω) (K := 1) (by omega)
      (fun s t => residualZeta law U s t ω)} ≤ 1 / 16 := by
  have h := pca_residual_mean_square_tail law U U (by omega) (by omega)
    (K := 1) (by omega) (C := 1) (by norm_num)
    (fun s t => integrable_law _) (M := 1 / 16)
    (fun s t => by simpa only [Nat.cast_one] using (raw_fourth_moment s t).le)
  norm_num at h ⊢
  exact h

#print axioms same_data_pca_mean_square

end
end MeanSquareExample

-- The vector theorem also covers an empty selected factor set.
example {p T : ℕ} (Y : Matrix (Fin p) (Fin T) ℝ) (z : Fin T → Fin T → ℝ) :
    pcaMeanSquare Y (K := 0) (Nat.zero_le T) z = 0 := by
  have hzero (t : Fin T) : pcaWeightedColumn Y (K := 0) (Nat.zero_le T) (fun s => z s t) = 0 :=
    Subsingleton.elim _ _
  simp [pcaMeanSquare, hzero]
