import PoetFormal.ResidualRecoveryBounds

/-! # Deterministic common-component reconstruction

The four error terms include the nonorthogonal alignment defect. A small Gram
defect itself bounds every alignment entry, without a separate spectral event.
-/
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

theorem alignment_entry_le_two {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ)
    (hR : matrixFrobenius (Rᵀ * R - 1) ≤ 1) (i j : Fin K) : |R i j| ≤ 2 := by
  have hd := (matrix_entry_abs_le_frobenius (Rᵀ * R - 1) j j).trans hR
  have he : (Rᵀ * R - 1) j j = (∑ k, R k j ^ 2) - 1 := by
    simp [Matrix.mul_apply, pow_two]
  rw [he] at hd
  have hs := Finset.single_le_sum (s := Finset.univ)
    (fun k _ => sq_nonneg (R k j)) (Finset.mem_univ i)
  nlinarith [(abs_le.mp hd).2, sq_abs (R i j), abs_nonneg (R i j)]

theorem pca_common_error_four_terms {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T) :
    let Y := B * Fᵀ + U
    let Q := pcaFactors Y hK
    let R := pcaAlignmentTranspose B F U hK
    let L := pcaLoadings Y hK - B * R
    let E := Q - F * R
    U - pcaResidual Y hK =
      L * Eᵀ + (L * Rᵀ) * Fᵀ + (B * R) * Eᵀ + (B * (R * Rᵀ - 1)) * Fᵀ := by
  dsimp only
  simp only [pcaResidual, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  abel

def commonComponentRadius (K : ℕ) (C l e a f : ℝ) : ℝ :=
  ((K : ℝ) + 2 * (K : ℝ) ^ 2 * C) * e +
    2 * (K : ℝ) ^ 2 * l * f + (K : ℝ) ^ 2 * C * a * f

theorem pca_common_entry_error_bound {p T K : ℕ}
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ)
    (U : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    {C l e a f : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ l) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hl1 : l ≤ 1) (ha1 : a ≤ 1)
    (hB : ∀ i j, |B i j| ≤ C) (hF : ∀ t j, |F t j| ≤ f)
    (hL : ∀ i j, |(pcaLoadings (B * Fᵀ + U) hK - B * pcaAlignmentTranspose B F U hK) i j| ≤ l)
    (hE : ∀ t j, |(pcaFactors (B * Fᵀ + U) hK - F * pcaAlignmentTranspose B F U hK) t j| ≤ e)
    (hA : matrixFrobenius ((pcaAlignmentTranspose B F U hK)ᵀ *
      pcaAlignmentTranspose B F U hK - 1) ≤ a) (i : Fin p) (t : Fin T) :
    |(U - pcaResidual (B * Fᵀ + U) hK) i t| ≤ commonComponentRadius K C l e a f := by
  let R := pcaAlignmentTranspose B F U hK
  let L := pcaLoadings (B * Fᵀ + U) hK - B * R
  let E := pcaFactors (B * Fᵀ + U) hK - F * R
  have hR : ∀ i j, |R i j| ≤ 2 := alignment_entry_le_two R (hA.trans ha1)
  have hD : ∀ i j, |(R * Rᵀ - 1) i j| ≤ a := by
    intro i j
    apply (matrix_entry_abs_le_frobenius _ i j).trans
    rw [← gram_identity_defects_equal]
    exact hA
  have h1 := matrix_product_entry_bound L Eᵀ hl hL (fun j t => hE t j) i t
  have h2 := matrix_product_entry_bound (L * Rᵀ) Fᵀ (by positivity)
    (fun i j => matrix_product_entry_bound L Rᵀ hl hL (fun k j => hR j k) i j)
    (fun j t => hF t j) i t
  have h3 := matrix_product_entry_bound (B * R) Eᵀ (by positivity)
    (fun i j => matrix_product_entry_bound B R hC hB hR i j) (fun j t => hE t j) i t
  have h4 := matrix_product_entry_bound (B * (R * Rᵀ - 1)) Fᵀ (by positivity)
    (fun i j => matrix_product_entry_bound B (R * Rᵀ - 1) hC hB hD i j)
    (fun j t => hF t j) i t
  have hsmall := mul_le_mul_of_nonneg_right hl1 (mul_nonneg (Nat.cast_nonneg K) he)
  rw [pca_common_error_four_terms]
  change |((L * Eᵀ + (L * Rᵀ) * Fᵀ + (B * R) * Eᵀ +
    (B * (R * Rᵀ - 1)) * Fᵀ : Matrix (Fin p) (Fin T) ℝ) i t)| ≤ _
  simp only [Matrix.add_apply]
  have hsum (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    have h1 := abs_add_le a b
    have h2 := abs_add_le (a + b) c
    have h3 := abs_add_le (a + b + c) d
    linarith
  have hs := hsum ((L * Eᵀ : Matrix (Fin p) (Fin T) ℝ) i t)
    ((L * Rᵀ * Fᵀ : Matrix (Fin p) (Fin T) ℝ) i t)
    ((B * R * Eᵀ : Matrix (Fin p) (Fin T) ℝ) i t)
    ((B * (R * Rᵀ - 1) * Fᵀ : Matrix (Fin p) (Fin T) ℝ) i t)
  unfold commonComponentRadius
  nlinarith only [h1, h2, h3, h4, hsmall, hs]

end
end PoetFormal
