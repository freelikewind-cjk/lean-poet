import PoetFormal.RelativeFrobenius

/-! # Deterministic C.12 bounds at the row-loading-error scale -/
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section
variable {p K : ℕ}

theorem matrixFrobenius_le_sqrt_rows (E : Matrix (Fin p) (Fin K) ℝ)
    {l : ℝ} (hl : 0 ≤ l) (hE : ∀ i, ‖WithLp.toLp 2 (E i)‖ ≤ l) :
    matrixFrobenius E ≤ Real.sqrt p * l := by
  apply (sq_le_sq₀ (matrixFrobenius_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hl)).mp
  rw [matrixFrobenius_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have he i : (∑ j, E i j ^ 2) ≤ l ^ 2 := by
    simpa only [EuclideanSpace.real_norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg _) (hE i) 2
  exact (Finset.sum_le_sum fun i _ => he i).trans_eq (by simp)

theorem alignment_opNorm_le_two (R : Matrix (Fin K) (Fin K) ℝ)
    (h : matrixFrobenius (R * Rᵀ - 1) ≤ 1) : ‖R‖ ≤ 2 := by
  have hsq : ‖R * Rᵀ‖ = ‖R‖ * ‖R‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,
      real_opNorm_transpose] using Matrix.l2_opNorm_conjTranspose_mul_self Rᵀ
  have hn : ‖R * Rᵀ‖ ≤ 2 := by
    have hone : ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by norm_num)
    calc
      _ = ‖(R * Rᵀ - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖R * Rᵀ - 1‖ + ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add ((matrix_opNorm_le_frobenius _).trans h) hone
      _ = _ := by norm_num
  rw [hsq] at hn
  nlinarith [norm_nonneg R]

theorem covarianceWhitener_norm_le_coercive_constant (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) {κ : ℝ} (hκ : 0 < κ) (hc : Coercive A κ) :
    ‖covarianceWhitener A‖ ≤ 1 + 1 / κ := by
  have h := covarianceWhitener_norm_sq_le A hA hκ hc
  nlinarith [sq_nonneg (‖covarianceWhitener A‖ - 1)]

theorem full_covariance_relative_row_bound (B L : Matrix (Fin p) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (N V : Matrix (Fin p) (Fin p) ℝ)
    (hp : 0 < p) (hN : N.PosSemidef) (hA : (B * Bᵀ + N).PosDef)
    {w l a r : ℝ} (hw : 0 ≤ w) (hl : 0 ≤ l)
    (hW : ‖covarianceWhitener (B * Bᵀ + N)‖ ≤ w)
    (hL : ∀ i, ‖WithLp.toLp 2 ((L - B * R) i)‖ ≤ l)
    (ha : matrixFrobenius (R * Rᵀ - 1) ≤ a) (ha1 : a ≤ 1)
    (hV : ‖V - N‖ ≤ r) :
    relativeFrobenius (B * Bᵀ + N) ((L * Lᵀ + V) - (B * Bᵀ + N)) ≤
      w ^ 2 * r + w ^ 2 * Real.sqrt p * l ^ 2 + 4 * w * l + a / Real.sqrt p := by
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have he := matrixFrobenius_le_sqrt_rows (L - B * R) hl hL
  have he2 := pow_le_pow_left₀ (matrixFrobenius_nonneg _) he 2
  have hw2 := pow_le_pow_left₀ (norm_nonneg _) hW 2
  have hR := alignment_opNorm_le_two R (ha.trans ha1)
  have hn0 := mul_le_mul hw2 hV (norm_nonneg _) (sq_nonneg w)
  have hn1 := mul_le_mul hw2 he2 (sq_nonneg _) (sq_nonneg w)
  have hn2 : 2 * ‖R‖ * ‖covarianceWhitener (B * Bᵀ + N)‖ * matrixFrobenius (L - B * R) ≤
      2 * 2 * w * (Real.sqrt p * l) := by
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hW
      (norm_nonneg _) (by norm_num)) he (matrixFrobenius_nonneg _) (by positivity)
  have hnum := add_le_add (add_le_add hn1 hn2) ha
  calc
    _ ≤ ‖covarianceWhitener (B * Bᵀ + N)‖ ^ 2 * ‖V - N‖ +
        (‖covarianceWhitener (B * Bᵀ + N)‖ ^ 2 * matrixFrobenius (L - B * R) ^ 2 +
          2 * ‖R‖ * ‖covarianceWhitener (B * Bᵀ + N)‖ * matrixFrobenius (L - B * R) +
          matrixFrobenius (R * Rᵀ - 1)) / Real.sqrt p := full_covariance_relative_bound B L R N V hp hN hA
    _ ≤ w ^ 2 * r + (w ^ 2 * (Real.sqrt p * l) ^ 2 + 2 * 2 * w * (Real.sqrt p * l) + a) / Real.sqrt p :=
      add_le_add hn0 (div_le_div_of_nonneg_right hnum hs.le)
    _ = _ := by field_simp; ring

end
end PoetFormal
