import PoetFormal.PrecisionLoading
import PoetFormal.PopulationSpectrum

/-! # Source spectral lower bounds as coercive Gram bounds -/
open scoped Matrix Matrix.Norms.L2Operator BigOperators RealInnerProductSpace
namespace PoetFormal
noncomputable section

theorem coercive_mono {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} {a b : ℝ}
    (hA : Coercive A a) (hba : b ≤ a) : Coercive A b := by
  intro x
  exact (mul_le_mul_of_nonneg_right hba (sq_nonneg _)).trans (hA x)

theorem coercive_diagonal {K : ℕ} (d : Fin K → ℝ) {a : ℝ} (ha : ∀ k, a ≤ d k) :
    Coercive (Matrix.diagonal d) a := by
  intro x
  simp only [matrixOperator, Matrix.inner_toEuclideanCLM, Matrix.mulVec_diagonal,
    EuclideanSpace.real_norm_sq_eq, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by nlinarith only [mul_le_mul_of_nonneg_right (ha k) (sq_nonneg (x k))]

theorem coercive_of_ordered_eigenvalues {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) {a : ℝ} (ha : ∀ k, a ≤ orderedMatrixEigenvalues A hA k) :
    Coercive A a := by
  let hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hs.eigenvectorBasis (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p)
  intro x
  have he k : b.repr (matrixOperator A x) k = orderedMatrixEigenvalues A hA k * b.repr x k :=
    hs.eigenvectorBasis_apply_self_apply (by simp) x k
  have hn : ‖b.repr x‖ = ‖x‖ := b.repr.norm_map x
  have hi : ⟪b.repr x, b.repr (matrixOperator A x)⟫ = ⟪x, matrixOperator A x⟫ :=
    b.repr.inner_map_map x (matrixOperator A x)
  rw [← hn, ← hi, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  change a * (b.repr x k) ^ 2 ≤ b.repr (matrixOperator A x) k * b.repr x k
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right (ha k) (sq_nonneg (b.repr x k))]

theorem inverse_loading_sqrt_dimension_bound {p K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (N : Matrix (Fin p) (Fin p) ℝ) (hN : N.IsHermitian)
    (hp : 0 < p) {κ d b v : ℝ} (hκ : 0 < κ) (hd : 0 < d)
    (hNc : Coercive N κ) (hGc : Coercive (Bᵀ * B) (d * p))
    (hB : ‖B‖ ≤ b * Real.sqrt p) (hV : ‖N‖ ≤ v) :
    ‖(B * Bᵀ + N)⁻¹ * B‖ ≤ ((1 + v / κ) * b / d) / Real.sqrt p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp'
  have h := inverse_loading_coercive_bound B N hN hκ (mul_pos hd hp') hNc hGc hB hV
  apply h.trans_eq
  field_simp
  nlinarith only [congrArg (fun x : ℝ => (κ + v) * b * x) (Real.sq_sqrt hp'.le)]

end
end PoetFormal
