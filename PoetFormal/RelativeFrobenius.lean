import PoetFormal.CovarianceWhitening

/-! # Dimension-normalized covariance-relative Frobenius loss

The weight is the canonical positive inverse square root of the population
matrix. The common loading directions contract after whitening.
-/
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section
variable {p K : ℕ}

def relativeFrobenius (A E : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  matrixFrobenius (covarianceWhitener A * E * (covarianceWhitener A)ᵀ) / Real.sqrt p

theorem relativeFrobenius_nonneg (A E : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ relativeFrobenius A E :=
  div_nonneg (matrixFrobenius_nonneg _) (Real.sqrt_nonneg _)

theorem relativeFrobenius_transpose (A E : Matrix (Fin p) (Fin p) ℝ) :
    relativeFrobenius A Eᵀ = relativeFrobenius A E := by
  unfold relativeFrobenius
  congr 1
  have he : covarianceWhitener A * Eᵀ * (covarianceWhitener A)ᵀ =
      (covarianceWhitener A * E * (covarianceWhitener A)ᵀ)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [he,matrixFrobenius_transpose]

theorem relativeFrobenius_add_le (A E F : Matrix (Fin p) (Fin p) ℝ) :
    relativeFrobenius A (E + F) ≤ relativeFrobenius A E + relativeFrobenius A F := by
  unfold relativeFrobenius
  rw [Matrix.mul_add,Matrix.add_mul,← add_div]
  exact div_le_div_of_nonneg_right (matrixFrobenius_add_le _ _) (Real.sqrt_nonneg _)

theorem relativeFrobenius_le_opNorm (A E : Matrix (Fin p) (Fin p) ℝ) (hp : 0 < p) :
    relativeFrobenius A E ≤ ‖covarianceWhitener A‖ ^ 2 * ‖E‖ := by
  have h := (matrixFrobenius_sandwich_opNorm (covarianceWhitener A) E).trans
    (mul_le_mul_of_nonneg_left (matrixFrobenius_le_sqrt_columns_opNorm E) (sq_nonneg _))
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  apply (div_le_iff₀ hs).mpr
  convert h using 1
  ring

theorem whitened_error_gram_frobenius (W : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin p) (Fin K) ℝ) :
    matrixFrobenius (W * (E * Eᵀ) * Wᵀ) ≤ ‖W‖ ^ 2 * matrixFrobenius E ^ 2 := by
  have he : W * (E * Eᵀ) * Wᵀ = (W * E) * (W * E)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he]
  have h := matrixFrobenius_mul_le (W * E) (W * E)ᵀ
  rw [matrixFrobenius_transpose,← pow_two] at h
  exact h.trans (by simpa only [mul_pow] using
    pow_le_pow_left₀ (matrixFrobenius_nonneg _) (matrixFrobenius_mul_opNorm_left W E) 2)

theorem whitened_loading_cross_frobenius (W : Matrix (Fin p) (Fin p) ℝ)
    (B E : Matrix (Fin p) (Fin K) ℝ) (R : Matrix (Fin K) (Fin K) ℝ)
    (hB : ‖W * B‖ ≤ 1) :
    matrixFrobenius (W * (B * R * Eᵀ) * Wᵀ) ≤ ‖R‖ * ‖W‖ * matrixFrobenius E := by
  have he : W * (B * R * Eᵀ) * Wᵀ = (W * B * R) * (W * E)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he]
  have hr : ‖W * B * R‖ ≤ ‖R‖ :=
    (Matrix.l2_opNorm_mul (W * B) R).trans (by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg R))
  have h := matrixFrobenius_mul_opNorm_left (W * B * R) (W * E)ᵀ
  rw [matrixFrobenius_transpose] at h
  exact h.trans (by
    convert mul_le_mul hr (matrixFrobenius_mul_opNorm_left W E) (matrixFrobenius_nonneg _)
      (norm_nonneg R) using 1
    ring)

theorem whitened_alignment_frobenius (W : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin K) ℝ) (D : Matrix (Fin K) (Fin K) ℝ)
    (hB : ‖W * B‖ ≤ 1) :
    matrixFrobenius (W * (B * D * Bᵀ) * Wᵀ) ≤ matrixFrobenius D := by
  have he : W * (B * D * Bᵀ) * Wᵀ = (W * B) * D * (W * B)ᵀ := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he]
  have hb : ‖W * B‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (W * B)]
  exact (matrixFrobenius_sandwich_opNorm (W * B) D).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (matrixFrobenius_nonneg D))

theorem full_covariance_error_decomposition (B L : Matrix (Fin p) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (N V : Matrix (Fin p) (Fin p) ℝ) :
    (L * Lᵀ + V) - (B * Bᵀ + N) =
      (L - B * R) * (L - B * R)ᵀ + B * R * (L - B * R)ᵀ +
      (B * R * (L - B * R)ᵀ)ᵀ + B * (R * Rᵀ - 1) * Bᵀ + (V - N) := by
  simp only [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_transpose,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
  abel

theorem full_covariance_relative_bound (B L : Matrix (Fin p) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (N V : Matrix (Fin p) (Fin p) ℝ)
    (hp : 0 < p) (hN : N.PosSemidef) (hA : (B * Bᵀ + N).PosDef) :
    relativeFrobenius (B * Bᵀ + N) ((L * Lᵀ + V) - (B * Bᵀ + N)) ≤
      ‖covarianceWhitener (B * Bᵀ + N)‖ ^ 2 * ‖V - N‖ +
      (‖covarianceWhitener (B * Bᵀ + N)‖ ^ 2 * matrixFrobenius (L - B * R) ^ 2 +
        2 * ‖R‖ * ‖covarianceWhitener (B * Bᵀ + N)‖ * matrixFrobenius (L - B * R) +
        matrixFrobenius (R * Rᵀ - 1)) / Real.sqrt p := by
  let A := B * Bᵀ + N
  let W := covarianceWhitener A
  let E := L - B * R
  have hWB : ‖W * B‖ ≤ 1 := whitened_loading_opNorm_le_one B N hN hA
  have h0 := div_le_div_of_nonneg_right (whitened_error_gram_frobenius W E) (Real.sqrt_nonneg (p : ℝ))
  have h1 := div_le_div_of_nonneg_right (whitened_loading_cross_frobenius W B E R hWB) (Real.sqrt_nonneg (p : ℝ))
  have h2 := div_le_div_of_nonneg_right (whitened_alignment_frobenius W B (R * Rᵀ - 1) hWB)
    (Real.sqrt_nonneg (p : ℝ))
  have h3 := relativeFrobenius_le_opNorm A (V - N) hp
  change relativeFrobenius A ((L * Lᵀ + V) - (B * Bᵀ + N)) ≤ _
  rw [full_covariance_error_decomposition B L R N V]
  have ht1 := relativeFrobenius_add_le A (E * Eᵀ) (B * R * Eᵀ)
  have ht2 := relativeFrobenius_add_le A (E * Eᵀ + B * R * Eᵀ) (B * R * Eᵀ)ᵀ
  have ht3 := relativeFrobenius_add_le A (E * Eᵀ + B * R * Eᵀ + (B * R * Eᵀ)ᵀ)
    (B * (R * Rᵀ - 1) * Bᵀ)
  have ht4 := relativeFrobenius_add_le A
    (E * Eᵀ + B * R * Eᵀ + (B * R * Eᵀ)ᵀ + B * (R * Rᵀ - 1) * Bᵀ) (V - N)
  rw [relativeFrobenius_transpose] at ht2
  change relativeFrobenius A (E * Eᵀ) ≤ _ at h0
  change relativeFrobenius A (B * R * Eᵀ) ≤ _ at h1
  change relativeFrobenius A (B * (R * Rᵀ - 1) * Bᵀ) ≤ _ at h2
  dsimp only [A,W,E] at *
  simp only [add_div,mul_div_assoc] at *
  linarith

end
end PoetFormal
