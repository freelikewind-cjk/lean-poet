import PoetFormal.SourceProductRates
import PoetFormal.AlignmentAsymptotic
import PoetFormal.Residual

/-! # Deterministic uniform loading bounds for the actual PCA estimator -/
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section
variable {p T K : ℕ}

theorem matrix_product_entry_bound {a b k : ℕ}
    (A : Matrix (Fin a) (Fin k) ℝ) (B : Matrix (Fin k) (Fin b) ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hA : ∀ i j, |A i j| ≤ u) (hB : ∀ i j, |B i j| ≤ v)
    (i : Fin a) (j : Fin b) : |(A * B) i j| ≤ (k : ℝ) * u * v := by
  calc
    _ ≤ ∑ l, |A i l * B l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin k, u * v := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]
      exact mul_le_mul (hA i l) (hB l j) (abs_nonneg _) hu
    _ = _ := by simp; ring

def rowMeanEnergy (Y : Matrix (Fin p) (Fin T) ℝ) (i : Fin p) : ℝ :=
  (∑ t, Y i t ^ 2) / (T : ℝ)

theorem rowMeanEnergy_nonneg (Y : Matrix (Fin p) (Fin T) ℝ) (i : Fin p) :
    0 ≤ rowMeanEnergy Y i := by unfold rowMeanEnergy; positivity

theorem observation_row_energy_bound (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    {C V W : ℝ} (_hC : 0 ≤ C) (hB : ∀ i j, |B i j| ≤ C)
    (hF : ∀ j, (∑ t, F t j ^ 2) / (T : ℝ) ≤ V)
    (hU : ∀ i, rowMeanEnergy U i ≤ W) (i : Fin p) :
    rowMeanEnergy (B * Fᵀ + U) i ≤ 2 * (K : ℝ) ^ 2 * C ^ 2 * V + 2 * W := by
  have hbs : (∑ j, B i j ^ 2) ≤ (K : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin K, C ^ 2 := Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
      _ = _ := by simp
  have hpoint (t : Fin T) : ((B * Fᵀ + U) i t) ^ 2 ≤
      2 * ((K : ℝ) * C ^ 2 * ∑ j, F t j ^ 2) + 2 * U i t ^ 2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) (fun j => F t j)
    have hm := mul_le_mul_of_nonneg_right hbs
      (show 0 ≤ ∑ j : Fin K, F t j ^ 2 from Finset.sum_nonneg fun j _ => sq_nonneg (F t j))
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    nlinarith [sq_nonneg ((∑ j, B i j * F t j) - U i t)]
  have hs := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun t _ => hpoint t) (Nat.cast_nonneg T)
  have hf : (∑ t, ∑ j, F t j ^ 2) / (T : ℝ) ≤ (K : ℝ) * V := by
    rw [Finset.sum_comm, Finset.sum_div]
    exact (Finset.sum_le_sum fun j _ => hF j).trans_eq (by simp)
  have he : (∑ t : Fin T, (2 * ((K : ℝ) * C ^ 2 * ∑ j, F t j ^ 2) + 2 * U i t ^ 2)) / (T : ℝ) =
      2 * ((K : ℝ) * C ^ 2) * ((∑ t, ∑ j, F t j ^ 2) / (T : ℝ)) + 2 * rowMeanEnergy U i := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, rowMeanEnergy]
    ring
  rw [he] at hs
  have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * ((K : ℝ) * C ^ 2) by positivity)
  change rowMeanEnergy (B * Fᵀ + U) i ≤ _ at hs
  nlinarith [hU i]

theorem normalized_error_product_bound (Y : Matrix (Fin p) (Fin T) ℝ)
    (E : Matrix (Fin T) (Fin K) ℝ) (hT : 0 < T)
    {V e : ℝ} (hV : 0 ≤ V) (he : 0 ≤ e)
    (hY : ∀ i, rowMeanEnergy Y i ≤ V)
    (hE : matrixFrobenius E ^ 2 / (T : ℝ) ≤ e) (i : Fin p) (j : Fin K) :
    |((T : ℝ)⁻¹ • (Y * E)) i j| ≤ Real.sqrt (V * e) := by
  have hcol : (∑ t, E t j ^ 2) / (T : ℝ) ≤ e := by
    apply le_trans _ hE
    rw [matrixFrobenius_sq]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ =>
      Finset.single_le_sum (fun k _ => sq_nonneg (E t k)) (Finset.mem_univ j)) (Nat.cast_nonneg T)
  have h := empirical_cross_bound hT (fun t => Y i t) (fun t => E t j) hV he (hY i) hcol
  simpa only [empiricalMoment, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, div_eq_mul_inv, mul_comm] using h

theorem pca_loading_entry_bound (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hT : 0 < T) (hK : K ≤ T) {C D z g V e : ℝ}
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hV : 0 ≤ V) (he : 0 ≤ e)
    (hB : ∀ i j, |B i j| ≤ C)
    (hR : ∀ i j, |pcaAlignmentTranspose B F U hK i j| ≤ D)
    (hcross : ∀ i j, |((T : ℝ)⁻¹ • (U * F)) i j| ≤ z)
    (hgram : ∀ i j, |(factorSampleGram F - 1) i j| ≤ g)
    (hY : ∀ i, rowMeanEnergy (B * Fᵀ + U) i ≤ V)
    (hE : pcaFactorMeanError B F U hK ≤ e) (i : Fin p) (j : Fin K) :
    |(pcaLoadings (B * Fᵀ + U) hK - B * pcaAlignmentTranspose B F U hK) i j| ≤
      (K : ℝ) * z * D + Real.sqrt (V * e) + (K : ℝ) ^ 2 * C * g * D := by
  let R : Matrix (Fin K) (Fin K) ℝ := pcaAlignmentTranspose B F U hK
  have h1 := matrix_product_entry_bound ((T : ℝ)⁻¹ • (U * F)) R hz hcross hR i j
  have h3 := matrix_product_entry_bound (B * (factorSampleGram F - 1)) R
    (show 0 ≤ (K : ℝ) * C * g by
      by_cases hk : K = 0
      · simp [hk]
      · have hg : 0 ≤ g := (abs_nonneg _).trans (hgram ⟨0, Nat.pos_of_ne_zero hk⟩ ⟨0, Nat.pos_of_ne_zero hk⟩)
        positivity)
    (fun i j => matrix_product_entry_bound B (factorSampleGram F - 1) hC hB hgram i j) hR i j
  have h2 := normalized_error_product_bound (B * Fᵀ + U)
    (pcaFactors (B * Fᵀ + U) hK - F * R) hT hV he hY
    (by simpa only [R, pca_error_matrix_energy] using hE) i j
  rw [pca_loading_error_decomposition]
  simp only [Matrix.add_apply]
  have h1' : |((T : ℝ)⁻¹ • (U * F * R)) i j| ≤ (K : ℝ) * z * D := by
    simpa only [Matrix.smul_mul] using h1
  have ha := abs_add_le (((T : ℝ)⁻¹ • (U * F * R)) i j +
    ((T : ℝ)⁻¹ • ((B * Fᵀ + U) * (pcaFactors (B * Fᵀ + U) hK - F * R))) i j)
    ((B * (factorSampleGram F - (1 : Matrix (Fin K) (Fin K) ℝ)) * R) i j)
  have hb := abs_add_le (((T : ℝ)⁻¹ • (U * F * R)) i j)
    (((T : ℝ)⁻¹ • ((B * Fᵀ + U) * (pcaFactors (B * Fᵀ + U) hK - F * R))) i j)
  change |(((T : ℝ)⁻¹ • (U * F * R)) i j +
    ((T : ℝ)⁻¹ • ((B * Fᵀ + U) * (pcaFactors (B * Fᵀ + U) hK - F * R))) i j) +
    (B * (factorSampleGram F - (1 : Matrix (Fin K) (Fin K) ℝ)) * R) i j| ≤ _
  nlinarith only [h1', h2, h3, ha, hb]

end
end PoetFormal
