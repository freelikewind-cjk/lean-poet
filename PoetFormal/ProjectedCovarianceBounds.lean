import PoetFormal.SpatialResidualProjection

/-! # Entrywise control under a bounded spatial projection

Sample error uses bounded absolute row sums. Population noise additionally
uses its original absolute row bound and small individual projection entries.
-/
open scoped Matrix BigOperators
namespace PoetFormal
noncomputable section

theorem matrix_product_entry_bound_by_row {p k b : ℕ}
    (A : Matrix (Fin p) (Fin k) ℝ) (B : Matrix (Fin k) (Fin b) ℝ)
    {D e : ℝ} (he : 0 ≤ e) (hA : ∀ i, ∑ j, |A i j| ≤ D)
    (hB : ∀ i j, |B i j| ≤ e) (i : Fin p) (j : Fin b) : |(A * B) i j| ≤ D * e := by
  calc
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |A i k| * e := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB k j) (abs_nonneg _)
    _ = (∑ k, |A i k|) * e := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA i) he

theorem matrix_product_entry_bound_by_column {p k b : ℕ}
    (A : Matrix (Fin p) (Fin k) ℝ) (B : Matrix (Fin k) (Fin b) ℝ)
    {e D : ℝ} (he : 0 ≤ e) (hA : ∀ i j, |A i j| ≤ e)
    (hB : ∀ j, ∑ i, |B i j| ≤ D) (i : Fin p) (j : Fin b) : |(A * B) i j| ≤ e * D := by
  have h := matrix_product_entry_bound_by_row Bᵀ Aᵀ he hB (fun i j => hA j i) j i
  simpa only [← Matrix.transpose_mul,Matrix.transpose_apply,mul_comm] using h

theorem left_complement_entry_bound {p b : ℕ}
    (P : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin p) (Fin b) ℝ)
    {D e : ℝ} (he : 0 ≤ e) (hP : ∀ i, ∑ j, |P i j| ≤ D)
    (hX : ∀ i j, |X i j| ≤ e) (i : Fin p) (j : Fin b) :
    |(((1 : Matrix (Fin p) (Fin p) ℝ) - P) * X) i j| ≤ (1 + D) * e := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply]
  have h := abs_sub (X i j) ((P * X) i j)
  have hp := matrix_product_entry_bound_by_row P X he hP hX i j
  nlinarith only [h,hX i j,hp]

theorem right_complement_entry_bound {p b : ℕ}
    (P : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin b) (Fin p) ℝ)
    {D e : ℝ} (he : 0 ≤ e) (hP : ∀ i, ∑ j, |P i j| ≤ D)
    (hX : ∀ i j, |X i j| ≤ e) (i : Fin b) (j : Fin p) :
    |(X * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ) i j| ≤ (1 + D) * e := by
  have h := left_complement_entry_bound P Xᵀ he hP (fun i j => hX j i) j i
  have ht : X * (1 - P)ᵀ = ((1 - P) * Xᵀ)ᵀ := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [ht]
  exact h

theorem complement_sandwich_entry_bound {p : ℕ}
    (P X : Matrix (Fin p) (Fin p) ℝ) {D e : ℝ}
    (hD : 0 ≤ D) (he : 0 ≤ e) (hP : ∀ i, ∑ j, |P i j| ≤ D)
    (hX : ∀ i j, |X i j| ≤ e) (i j : Fin p) :
    |(((1 : Matrix (Fin p) (Fin p) ℝ) - P) * X * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ) i j| ≤ (1 + D) ^ 2 * e := by
  have h := right_complement_entry_bound P (((1 : Matrix (Fin p) (Fin p) ℝ) - P) * X) (by positivity)
    hP (left_complement_entry_bound P X he hP hX) i j
  nlinarith only [h]

theorem complement_noise_error_bound {p : ℕ}
    (P N : Matrix (Fin p) (Fin p) ℝ) {D a v : ℝ}
    (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hP : ∀ i j, |P i j| ≤ a) (hrow : ∀ i, ∑ j, |P i j| ≤ D)
    (hN : ∀ i, ∑ j, |N i j| ≤ v) (hNs : Nᵀ = N) (i j : Fin p) :
    |(((1 : Matrix (Fin p) (Fin p) ℝ) - P) * N * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ - N) i j| ≤ a * v * (2 + D) := by
  have hcol : ∀ j, ∑ i, |N i j| ≤ v := by
    intro j
    have hs (i : Fin p) : N i j = N j i := congrArg (fun A => A j i) hNs
    simpa only [hs] using hN j
  have hPN := matrix_product_entry_bound_by_column P N ha hP hcol
  have hNP (i j : Fin p) : |(N * Pᵀ) i j| ≤ a * v := by
    have hh := hPN j i
    have ht : N * Pᵀ = (P * N)ᵀ := by simp only [Matrix.transpose_mul,hNs]
    simpa only [ht,Matrix.transpose_apply] using hh
  have hPNP := matrix_product_entry_bound_by_column (P * N) Pᵀ (mul_nonneg ha hv) hPN hrow i j
  have hid : ((1 : Matrix (Fin p) (Fin p) ℝ) - P) * N * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ - N = -(P * N) - N * Pᵀ + P * N * Pᵀ := by
    simp only [Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one]
    abel
  rw [hid]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply]
  have h1 := abs_add_le (-(P * N) i j - (N * Pᵀ) i j) ((P * N * Pᵀ) i j)
  have h2 := abs_sub (-(P * N) i j) ((N * Pᵀ) i j)
  simp only [abs_neg] at h2
  nlinarith only [h1,h2,hPN i j,hNP i j,hPNP]

theorem projected_factor_identity {p K : ℕ}
    (P : Matrix (Fin p) (Fin p) ℝ) (B L : Matrix (Fin p) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (hPL : P * L = L) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B = -(((1 : Matrix (Fin p) (Fin p) ℝ) - P) * ((L - B * R) * Rᵀ)) -
      ((1 : Matrix (Fin p) (Fin p) ℝ) - P) * (B * (R * Rᵀ - (1 : Matrix (Fin K) (Fin K) ℝ))) := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
    ← Matrix.mul_assoc,hPL]
  abel

theorem projected_factor_entry_bound {p K : ℕ}
    (P : Matrix (Fin p) (Fin p) ℝ) (B L : Matrix (Fin p) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) (hPL : P * L = L)
    {D C r l a : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hP : ∀ i, ∑ j, |P i j| ≤ D)
    (hB : ∀ i k, |B i k| ≤ C) (hR : ∀ k j, |R k j| ≤ r)
    (hE : ∀ i k, |(L - B * R) i k| ≤ l) (hA : ∀ k j, |(R * Rᵀ - (1 : Matrix (Fin K) (Fin K) ℝ)) k j| ≤ a)
    (i : Fin p) (k : Fin K) :
    |(((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B) i k| ≤ (1 + D) * (K : ℝ) * (l * r + C * a) := by
  have h1 := left_complement_entry_bound P ((L - B * R) * Rᵀ) (by positivity) hP
    (matrix_product_entry_bound _ _ hl hE (fun k j => hR j k)) i k
  have h2 := left_complement_entry_bound P (B * (R * Rᵀ - (1 : Matrix (Fin K) (Fin K) ℝ))) (by positivity) hP
    (matrix_product_entry_bound _ _ hC hB hA) i k
  rw [projected_factor_identity P B L R hPL,Matrix.sub_apply,Matrix.neg_apply]
  have h3 := abs_sub (-((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * ((L - B * R) * Rᵀ)) i k))
    ((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * (B * (R * Rᵀ - (1 : Matrix (Fin K) (Fin K) ℝ)))) i k)
  simp only [abs_neg] at h3
  nlinarith only [h1,h2,h3]

theorem projected_covariance_error_bound {p K : ℕ}
    (P S N : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin K) ℝ)
    {D a v e b : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (he : 0 ≤ e) (hb : 0 ≤ b)
    (hP : ∀ i j, |P i j| ≤ a) (hrow : ∀ i, ∑ j, |P i j| ≤ D)
    (hN : ∀ i, ∑ j, |N i j| ≤ v) (hNs : Nᵀ = N)
    (hS : ∀ i j, |(S - (B * Bᵀ + N)) i j| ≤ e)
    (hB : ∀ i k, |(((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B) i k| ≤ b) (i j : Fin p) :
    |(((1 : Matrix (Fin p) (Fin p) ℝ) - P) * S * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ - N) i j| ≤
      (1 + D) ^ 2 * e + a * v * (2 + D) + (K : ℝ) * b ^ 2 := by
  have hs := complement_sandwich_entry_bound P (S - (B * Bᵀ + N)) hD he hrow hS i j
  have hn := complement_noise_error_bound P N ha hv hP hrow hN hNs i j
  have hb' := matrix_product_entry_bound (((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B) ((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B)ᵀ) hb hB
    (fun i j => hB j i) i j
  have hbb : ((1 - P) * B) * ((1 - P) * B)ᵀ = (1 - P) * (B * Bᵀ) * (1 - P)ᵀ := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hid : ((1 : Matrix (Fin p) (Fin p) ℝ) - P) * S * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ - N =
      ((1 : Matrix (Fin p) (Fin p) ℝ) - P) * (S - (B * Bᵀ + N)) * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ +
      (((1 : Matrix (Fin p) (Fin p) ℝ) - P) * N * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ - N) + (((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B) * (((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B)ᵀ := by
    rw [hbb]
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc]
    abel
  rw [hid]
  simp only [Matrix.add_apply]
  have h1 := abs_add_le ((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * (S - (B * Bᵀ + N)) * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ) i j)
    ((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * N * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ - N) i j)
  have h2 := abs_add_le (((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * (S - (B * Bᵀ + N)) * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ) i j) +
    ((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * N * ((1 : Matrix (Fin p) (Fin p) ℝ) - P)ᵀ - N) i j)) (((((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B) * (((1 : Matrix (Fin p) (Fin p) ℝ) - P) * B)ᵀ) i j)
  nlinarith only [hs,hn,hb',h1,h2]

end
end PoetFormal
