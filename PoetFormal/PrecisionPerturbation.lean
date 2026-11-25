import PoetFormal.PrecisionLoading
import PoetFormal.RelativeFrobenius

/-! # Factor-structured full precision perturbation

Pair each loading error with an inverse-covariance loading product. This
retains the strong-factor cancellation even if the unweighted covariance
error is large. No small-full-covariance-error premise is used.
-/
open scoped Matrix Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

theorem matrix_opNorm_mul_three {m n k l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin l) ℝ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A B) (norm_nonneg C))

theorem matrix_opNorm_mul_four {m n k l j : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin l) ℝ) (D : Matrix (Fin l) (Fin j) ℝ) :
    ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (matrix_opNorm_mul_three A B C) (norm_nonneg D))

theorem full_covariance_linear_error_decomposition {p K : ℕ}
    (B L : Matrix (Fin p) (Fin K) ℝ) (R : Matrix (Fin K) (Fin K) ℝ)
    (N V : Matrix (Fin p) (Fin p) ℝ) :
    (L * Lᵀ + V) - (B * Bᵀ + N) =
      L * (L - B * R)ᵀ + (L - B * R) * Rᵀ * Bᵀ +
        B * (R * Rᵀ - 1) * Bᵀ + (V - N) := by
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

theorem full_precision_factor_error_bound {p K : ℕ}
    (B L : Matrix (Fin p) (Fin K) ℝ) (R : Matrix (Fin K) (Fin K) ℝ)
    (N V : Matrix (Fin p) (Fin p) ℝ)
    (hA : (L * Lᵀ + V).PosDef) (hS : (B * Bᵀ + N).PosDef) :
    ‖(L * Lᵀ + V)⁻¹ - (B * Bᵀ + N)⁻¹‖ ≤
      ‖(L * Lᵀ + V)⁻¹ * L‖ * ‖L - B * R‖ * ‖(B * Bᵀ + N)⁻¹‖ +
      ‖(L * Lᵀ + V)⁻¹‖ * ‖L - B * R‖ * ‖R‖ * ‖(B * Bᵀ + N)⁻¹ * B‖ +
      ‖(L * Lᵀ + V)⁻¹‖ * ‖B‖ * ‖R * Rᵀ - 1‖ * ‖(B * Bᵀ + N)⁻¹ * B‖ +
      ‖(L * Lᵀ + V)⁻¹‖ * ‖V - N‖ * ‖(B * Bᵀ + N)⁻¹‖ := by
  let A := L * Lᵀ + V
  let S := B * Bᵀ + N
  let E := L - B * R
  let D := R * Rᵀ - 1
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hSi : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hid : S⁻¹ - A⁻¹ = A⁻¹ * (A - S) * S⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hAi, Matrix.one_mul, Matrix.mul_assoc, hSi, Matrix.mul_one]
  have hdec : A - S = L * Eᵀ + E * Rᵀ * Bᵀ + B * D * Bᵀ + (V - N) :=
    full_covariance_linear_error_decomposition B L R N V
  have hSt : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hSB : ‖Bᵀ * S⁻¹‖ = ‖S⁻¹ * B‖ := by
    rw [← real_opNorm_transpose (S⁻¹ * B), Matrix.transpose_mul, hSt]
  let X := A⁻¹ * L * Eᵀ * S⁻¹
  let Y := A⁻¹ * E * Rᵀ * (Bᵀ * S⁻¹)
  let Z := A⁻¹ * B * D * (Bᵀ * S⁻¹)
  let Q := A⁻¹ * (V - N) * S⁻¹
  have heq : A⁻¹ * (A - S) * S⁻¹ = X + Y + Z + Q := by
    rw [hdec]
    simp only [X, Y, Z, Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hx : ‖X‖ ≤ ‖A⁻¹ * L‖ * ‖E‖ * ‖S⁻¹‖ := by
    simpa only [X, real_opNorm_transpose] using matrix_opNorm_mul_three (A⁻¹ * L) Eᵀ S⁻¹
  have hy : ‖Y‖ ≤ ‖A⁻¹‖ * ‖E‖ * ‖R‖ * ‖S⁻¹ * B‖ := by
    simpa only [Y, real_opNorm_transpose, hSB] using matrix_opNorm_mul_four A⁻¹ E Rᵀ (Bᵀ * S⁻¹)
  have hz : ‖Z‖ ≤ ‖A⁻¹‖ * ‖B‖ * ‖D‖ * ‖S⁻¹ * B‖ := by
    simpa only [Z, hSB] using matrix_opNorm_mul_four A⁻¹ B D (Bᵀ * S⁻¹)
  have hq := matrix_opNorm_mul_three A⁻¹ (V - N) S⁻¹
  change ‖A⁻¹ - S⁻¹‖ ≤ _
  rw [norm_sub_rev, hid, heq]
  have hsum : ‖X + Y + Z + Q‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ + ‖Q‖ := by
    linarith only [norm_add_le X Y, norm_add_le (X + Y) Z, norm_add_le (X + Y + Z) Q]
  exact hsum.trans (add_le_add (add_le_add (add_le_add hx hy) hz) hq)

end
end PoetFormal
