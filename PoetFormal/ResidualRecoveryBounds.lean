import PoetFormal.LoadingAsymptotic

/-! # Actual PCA residual error from factor, loading, and alignment recovery

The error budget is derived from the actual estimators. The three terms retain
the alignment Gram defect; the alignment is not assumed orthogonal.
-/
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

theorem rowMeanEnergy_product_le {p T K : ℕ}
    (A : Matrix (Fin p) (Fin K) ℝ) (X : Matrix (Fin T) (Fin K) ℝ) (i : Fin p) :
    rowMeanEnergy (A * Xᵀ) i ≤
      (∑ k, A i k ^ 2) * (matrixFrobenius X ^ 2 / (T : ℝ)) := by
  have h := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => X t k))
    (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  simpa only [rowMeanEnergy, Matrix.mul_apply, Matrix.transpose_apply,
    ← Finset.mul_sum, matrixFrobenius_sq, matrixEntrySquareSum, mul_div_assoc] using h

theorem rowMeanEnergy_three_le {p T : ℕ}
    (A B C : Matrix (Fin p) (Fin T) ℝ) (i : Fin p) :
    rowMeanEnergy (A + B + C) i ≤
      3 * (rowMeanEnergy A i + rowMeanEnergy B i + rowMeanEnergy C i) := by
  have h := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    show (A i t + B i t + C i t) ^ 2 ≤ 3 * (A i t ^ 2 + B i t ^ 2 + C i t ^ 2) by
      nlinarith [sq_nonneg (A i t - B i t), sq_nonneg (B i t - C i t),
        sq_nonneg (A i t - C i t)]) (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  simpa only [rowMeanEnergy, Matrix.add_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum, add_div, mul_div_assoc] using h

theorem pca_residual_error_decomposition {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    let Y := B * Fᵀ + U
    let Q := pcaFactors Y hK
    let R := pcaAlignmentTranspose B F U hK
    U - pcaResidual Y hK =
      (pcaLoadings Y hK - B * R) * Qᵀ +
      (B * R) * (Q - F * R)ᵀ + (B * (R * Rᵀ - 1)) * Fᵀ := by
  dsimp only
  simp only [pcaResidual, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  abel

theorem sum_row_sq_le_entry_bound {p K : ℕ} (A : Matrix (Fin p) (Fin K) ℝ)
    {b : ℝ} (hA : ∀ i j, |A i j| ≤ b) (i : Fin p) :
    (∑ j, A i j ^ 2) ≤ (K : ℝ) * b ^ 2 := by
  calc
    _ ≤ ∑ _j : Fin K, b ^ 2 := Finset.sum_le_sum fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
    _ = _ := by simp

theorem pca_residual_row_error_bound {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hT : 0 < T) (hK : K ≤ T)
    {C D l e a V : ℝ} (hC : 0 ≤ C) (_he : 0 ≤ e) (_hV : 0 ≤ V)
    (hB : ∀ i j, |B i j| ≤ C)
    (hR : ∀ i j, |pcaAlignmentTranspose B F U hK i j| ≤ D)
    (hL : ∀ i j, |(pcaLoadings (B * Fᵀ + U) hK - B * pcaAlignmentTranspose B F U hK) i j| ≤ l)
    (hE : pcaFactorMeanError B F U hK ≤ e)
    (hA : matrixFrobenius (pcaAlignmentTranspose B F U hK *
      (pcaAlignmentTranspose B F U hK)ᵀ - 1) ≤ a)
    (hF : matrixFrobenius F ^ 2 / (T : ℝ) ≤ V) (i : Fin p) :
    rowMeanEnergy (U - pcaResidual (B * Fᵀ + U) hK) i ≤
      3 * ((K : ℝ) ^ 2 * l ^ 2 +
        (K : ℝ) ^ 3 * C ^ 2 * D ^ 2 * e + (K : ℝ) ^ 3 * C ^ 2 * a ^ 2 * V) := by
  let Y := B * Fᵀ + U
  let Q := pcaFactors Y hK
  let R := pcaAlignmentTranspose B F U hK
  let L := pcaLoadings Y hK - B * R
  have hQ : matrixFrobenius Q ^ 2 / (T : ℝ) = K := by
    rw [normalized_columns_energy Q (pcaFactors_gram _ _)]
    field_simp
  have h1 := rowMeanEnergy_product_le L Q i
  rw [hQ] at h1
  have hl := mul_le_mul_of_nonneg_right (sum_row_sq_le_entry_bound L hL i)
    (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  have h2 := rowMeanEnergy_product_le (B * R) (Q - F * R) i
  have he' : matrixFrobenius (Q - F * R) ^ 2 / (T : ℝ) ≤ e := by
    simpa only [Q, Y, R, pca_error_matrix_energy] using hE
  have hbr := sum_row_sq_le_entry_bound (B * R)
    (fun i j => matrix_product_entry_bound B R hC hB hR i j) i
  have hm2 := mul_le_mul hbr he' (by positivity) (by positivity)
  have h3 := rowMeanEnergy_product_le (B * (R * Rᵀ - 1)) F i
  have hba := sum_row_sq_le_entry_bound (B * (R * Rᵀ - 1))
    (fun i j => matrix_product_entry_bound B (R * Rᵀ - 1) hC hB
      (fun k j => (matrix_entry_abs_le_frobenius _ k j).trans hA) i j) i
  have hm3 := mul_le_mul hba hF (by positivity) (by positivity)
  have hs := rowMeanEnergy_three_le (L * Qᵀ) ((B * R) * (Q - F * R)ᵀ)
    ((B * (R * Rᵀ - 1)) * Fᵀ) i
  rw [pca_residual_error_decomposition]
  change rowMeanEnergy (L * Qᵀ + (B * R) * (Q - F * R)ᵀ +
    (B * (R * Rᵀ - 1)) * Fᵀ) i ≤ _
  nlinarith only [h1, hl, h2, hm2, h3, hm3, hs]

end
end PoetFormal
