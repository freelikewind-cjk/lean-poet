import PoetFormal.CovarianceWhitening

/-! # Inverse-covariance loading products at the strong-factor scale

The identity below uses the loading Gram inverse, not a small absolute error
of the full covariance. A Gram lower bound proportional to p and loading
norm proportional to sqrt(p) yield the essential inverse-sqrt(p) factor.
-/
open scoped Matrix Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section
variable {p K : ℕ}

theorem inverse_loading_identity (B : Matrix (Fin p) (Fin K) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ)
    (hA : IsUnit (B * Bᵀ + N)) (hG : IsUnit (Bᵀ * B)) :
    (B * Bᵀ + N)⁻¹ * B =
      (B - (B * Bᵀ + N)⁻¹ * N * B) * (Bᵀ * B)⁻¹ := by
  let A := B * Bᵀ + N
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hGi : (Bᵀ * B) * (Bᵀ * B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hid : A⁻¹ * B * (Bᵀ * B) = B - A⁻¹ * N * B := by
    have hh := congrArg (fun X : Matrix (Fin p) (Fin p) ℝ => X * B) hAi
    dsimp [A] at hh ⊢
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc] at hh ⊢
    exact eq_sub_of_add_eq hh
  change A⁻¹ * B = (B - A⁻¹ * N * B) * (Bᵀ * B)⁻¹
  rw [← hid, Matrix.mul_assoc, hGi, Matrix.mul_one]

theorem inverse_loading_opNorm_bound (B : Matrix (Fin p) (Fin K) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ)
    (hA : IsUnit (B * Bᵀ + N)) (hG : IsUnit (Bᵀ * B)) :
    ‖(B * Bᵀ + N)⁻¹ * B‖ ≤
      (1 + ‖(B * Bᵀ + N)⁻¹‖ * ‖N‖) * ‖B‖ * ‖(Bᵀ * B)⁻¹‖ := by
  rw [inverse_loading_identity B N hA hG]
  have hsub : ‖B - (B * Bᵀ + N)⁻¹ * N * B‖ ≤
      (1 + ‖(B * Bᵀ + N)⁻¹‖ * ‖N‖) * ‖B‖ := by
    have hm := (Matrix.l2_opNorm_mul ((B * Bᵀ + N)⁻¹ * N) B).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul (B * Bᵀ + N)⁻¹ N) (norm_nonneg B))
    have hs := norm_sub_le B ((B * Bᵀ + N)⁻¹ * N * B)
    nlinarith only [hm, hs]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hsub (norm_nonneg _))

theorem inverse_loading_coercive_bound (B : Matrix (Fin p) (Fin K) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ) (hN : N.IsHermitian)
    {κ ell b v : ℝ} (hκ : 0 < κ) (hell : 0 < ell)
    (hNc : Coercive N κ) (hGc : Coercive (Bᵀ * B) ell)
    (hB : ‖B‖ ≤ b) (hV : ‖N‖ ≤ v) :
    ‖(B * Bᵀ + N)⁻¹ * B‖ ≤ (1 + v / κ) * b / ell := by
  have hBh : (B * Bᵀ).IsHermitian := by simpa using Matrix.isHermitian_mul_conjTranspose_self B
  have hAh := hBh.add hN
  have hAc := coercive_signal_add B N hNc
  have hGh : (Bᵀ * B).IsHermitian := by simpa using Matrix.isHermitian_conjTranspose_mul_self B
  have hAi := inverse_opNorm_le_of_coercive hAh hκ hAc
  have hGi := inverse_opNorm_le_of_coercive hGh hell hGc
  have hb := (norm_nonneg B).trans hB
  have hv := (norm_nonneg N).trans hV
  have hprod : 1 + ‖(B * Bᵀ + N)⁻¹‖ * ‖N‖ ≤ 1 + v / κ := by
    have hh := mul_le_mul hAi hV (norm_nonneg _) (by positivity : 0 ≤ 1 / κ)
    simpa only [one_div, inv_mul_eq_div, add_comm] using add_le_add_left hh 1
  have h := inverse_loading_opNorm_bound B N (posDef_of_coercive hAh hκ hAc).isUnit
    (posDef_of_coercive hGh hell hGc).isUnit
  apply h.trans
  have hh := mul_le_mul (mul_le_mul hprod hB (norm_nonneg _) (by positivity)) hGi
    (norm_nonneg _) (by positivity)
  simpa only [mul_one_div] using hh

end
end PoetFormal
