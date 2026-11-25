import PoetFormal.FactorCrossMoments

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal Matrix

#print axioms norm_square_average_tail
#print axioms norm_square_max_tail
#print axioms mean_inner_sq_le
#print axioms pca_cross_column_sq_le
#print axioms pca_cross_eta_tail
#print axioms pca_cross_xi_tail
#print axioms loading_noise_inner
#print axioms pca_factor_cross_tails

namespace CrossMomentExample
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

def B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
def U (ω : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => ω
def F (_ : Fin 2) (ω : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => ω)
def Y (ω : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  B * (Matrix.of (fun t k => F t ω k))ᵀ + U ω

theorem f_norm_fourth (t : Fin 2) (ω : ℝ) : ‖F t ω‖ ^ 4 = ω ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, EuclideanSpace.real_norm_sq_eq]
  simp [F]
  ring

theorem noise_eq (t : Fin 2) (ω : ℝ) : normalizedLoadingNoise B U t ω = F t ω := by
  ext k
  simp [normalizedLoadingNoise, loadingNoise, B, U, F]

theorem moment (t : Fin 2) : (∫ ω, ‖F t ω‖ ^ 4 ∂law) = 1 / 2 := by
  rw [integral_law]
  norm_num [f_norm_fourth]

-- Perfect dependence between F and U is deliberate: this checks these moment
-- lemmas, not all the uncorrelated-factor/mixing assumptions of the final model.
theorem same_data_cross_tails :
    (law.real {ω | ∃ t, Real.sqrt (16 * Real.sqrt 2) <
      ‖pcaWeightedColumn (Y ω) (K := 1) (by omega) (fun s => factorEta B F U s t ω)‖} ≤ 1 / 16) ∧
    (law.real {ω | ∃ t, Real.sqrt (16 * Real.sqrt 2) <
      ‖pcaWeightedColumn (Y ω) (K := 1) (by omega) (fun s => factorXi B F U s t ω)‖} ≤ 1 / 16) := by
  have h := pca_factor_cross_tails law Y U B F (by omega) (by omega) (by omega)
    (a := 4) (b := 4) (by norm_num) (by norm_num)
    (fun _ => integrable_law _) (fun _ => integrable_law _)
    (MF := 1 / 2) (MW := 1 / 2) (fun t => (moment t).le)
    (fun t => by simpa only [noise_eq] using (moment t).le)
  norm_num at h ⊢
  exact h

-- Orientations differ: eta_{0,1}=10, xi_{0,1}=12 for these concrete arrays.
example :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2
    let U : Unit → Matrix (Fin 1) (Fin 2) ℝ := fun _ => Matrix.of fun _ t => if t = 0 then 3 else 5
    let F : Fin 2 → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun t _ => WithLp.toLp 2 (fun _ => if t = 0 then 1 else 2)
    factorEta B F U 0 1 () = 10 ∧ factorXi B F U 0 1 () = 12 := by
  norm_num [factorEta, factorXi, loadingNoise, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_one]

end
end CrossMomentExample

#print axioms CrossMomentExample.same_data_cross_tails
