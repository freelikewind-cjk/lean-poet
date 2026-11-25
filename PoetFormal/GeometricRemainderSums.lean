import PoetFormal.CantorStoppingSchedule
import Mathlib.Data.Nat.Cast.Order.Field

/-! # Power sums of the actual shrinking remainders

Positive powers sum geometrically, including the terminal remainder.
There is no extraneous factor equal to the number of extraction stages.
-/

namespace PoetFormal
noncomputable section

theorem dyadic_rpow_factor {A : ℝ} (hA : 0 ≤ A) (e : ℝ) (j : ℕ) :
    (A / (2 : ℝ) ^ j) ^ e = A ^ e * ((1 / 2 : ℝ) ^ e) ^ j := by
  rw [Real.div_rpow hA (by positivity)]
  have hp : ((2 : ℝ) ^ j) ^ e = ((2 : ℝ) ^ e) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (j : ℝ) e, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hp, div_eq_mul_inv, ← inv_pow]
  congr 2
  rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]

theorem finite_geometric_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, q ^ j) ≤ 1 / (1 - q) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - q)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hq0 k]

theorem dyadic_size_rpow_sum {A e : ℝ} (hA : 0 ≤ A) (he : 0 < e)
    (n : ℕ → ℝ) (k : ℕ) (hn : ∀ j < k, 0 ≤ n j)
    (hbound : ∀ j < k, n j ≤ A / (2 : ℝ) ^ j) :
    (∑ j ∈ Finset.range k, (n j) ^ e) ≤ A ^ e / (1 - (1 / 2 : ℝ) ^ e) := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, A ^ e * ((1 / 2 : ℝ) ^ e) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← dyadic_rpow_factor hA]
      exact Real.rpow_le_rpow (hn j (Finset.mem_range.mp hj)) (hbound j (Finset.mem_range.mp hj)) he.le
    _ = A ^ e * ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ e) ^ j := by rw [Finset.mul_sum]
    _ ≤ A ^ e * (1 / (1 - (1 / 2 : ℝ) ^ e)) :=
      mul_le_mul_of_nonneg_left (finite_geometric_sum_le (Real.rpow_nonneg (by norm_num) e)
        (Real.rpow_lt_one (by norm_num) (by norm_num) he) k) (Real.rpow_nonneg hA e)
    _ = _ := by ring

theorem scaledCantorStop_real_card_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) {j : ℕ} (hj : j ≤ scaledCantorStop hq0 hq1 s hB) :
    ((scaledCantorRemainder s q B (by omega) j).card : ℝ) ≤ (s.card : ℝ) / (2 : ℝ) ^ j := by
  have h : ((scaledCantorRemainder s q B (by omega) j).card : ℝ) ≤ ((s.card / 2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast scaledCantorStop_card_bound hq0 hq1 s hB hj
  exact h.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_div_le : ((s.card / 2 ^ j : ℕ) : ℝ) ≤ (s.card : ℝ) / (2 ^ j : ℕ)))

theorem scaledCantorStop_power_sum {q e : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (he : 0 < e) :
    (∑ j ∈ Finset.range (scaledCantorStop hq0 hq1 s hB + 1),
      ((scaledCantorRemainder s q B (by omega) j).card : ℝ) ^ e) ≤
      (s.card : ℝ) ^ e / (1 - (1 / 2 : ℝ) ^ e) :=
  dyadic_size_rpow_sum (Nat.cast_nonneg s.card) he _ _ (fun _ _ => Nat.cast_nonneg _)
    (fun _ hj => scaledCantorStop_real_card_bound hq0 hq1 s hB (by omega))

theorem scaledCantorStop_change_card_lower {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    {j : ℕ} (hj : j < scaledCantorStop hq0 hq1 s hB) :
    cantorGapScale q * B / 2 < ((scaledCantorRemainder s q B (by omega) (j + 1)).card : ℝ) := by
  have hsize : (B : ℝ) < (scaledCantorRemainder s q B (by omega) j).card := by
    exact_mod_cast scaledCantorStop_before hq0 hq1 s hB hj
  have hm := mul_lt_mul_of_pos_left hsize (cantorGapScale_pos hq1)
  have hl := scaledCantorStop_adjacent_lower hq0 hq1 s hB hscale hj
  linarith

end
end PoetFormal
