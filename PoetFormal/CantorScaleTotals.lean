import PoetFormal.CantorPolynomialBudgets
import PoetFormal.GeometricRemainderSums

/-! # Geometric control of the complete numerical scale sum -/

namespace PoetFormal
noncomputable section

theorem scaledCantorStop_prefix_power_sum {q e : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (he : 0 < e) :
    (∑ j ∈ Finset.range (scaledCantorStop hq0 hq1 s hB),
      ((scaledCantorRemainder s q B (by omega) j).card : ℝ) ^ e) ≤
      (s.card : ℝ) ^ e / (1 - (1 / 2 : ℝ) ^ e) := by
  have h := scaledCantorStop_power_sum hq0 hq1 s hB he
  rw [Finset.sum_range_succ] at h
  have hn := Real.rpow_nonneg (Nat.cast_nonneg
    (scaledCantorRemainder s q B (by omega) (scaledCantorStop hq0 hq1 s hB)).card) e
  linarith

theorem scaledCantorStop_shifted_power_sum {q e : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (he : 0 < e) :
    (∑ j ∈ Finset.range (scaledCantorStop hq0 hq1 s hB),
      ((scaledCantorRemainder s q B (by omega) (j + 1)).card : ℝ) ^ e) ≤
      (s.card : ℝ) ^ e / (1 - (1 / 2 : ℝ) ^ e) := by
  have h := scaledCantorStop_power_sum hq0 hq1 s hB he
  rw [Finset.sum_range_succ'] at h
  have hn := Real.rpow_nonneg (Nat.cast_nonneg
    (scaledCantorRemainder s q B (by omega) 0).card) e
  linarith

theorem stoppedCantorScale_sum_le {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hp : 0 < 1 + r / rt - r) (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B)
    (hscale : 4 ≤ cantorGapScale q * B) :
    (∑ i, stoppedCantorScale hq0.le hq1 s hB c r ct rt i) ≤
      (cantorRootScaleCoefficient q c r ct rt + cantorChangeScaleCoefficient q r ct rt) *
        (s.card : ℝ) ^ (1 + r / rt - r) / (1 - (1 / 2 : ℝ) ^ (1 + r / rt - r)) +
      ((scaledCantorStop hq0.le hq1 s hB : ℝ) * cantorLeafWindowConstant q r rt +
        cantorTerminalScaleCoefficient q r rt) * (B : ℝ) ^ (1 + r / rt) := by
  let k := scaledCantorStop hq0.le hq1 s hB
  let R := scaledCantorRemainder s q B (by omega)
  let p := 1 + r / rt - r
  let P := cantorRootScaleCoefficient q c r ct rt
  let Z := cantorChangeScaleCoefficient q r ct rt
  let J := cantorLeafWindowConstant q r rt
  let T := cantorTerminalScaleCoefficient q r rt
  let G := (s.card : ℝ) ^ p / (1 - (1 / 2 : ℝ) ^ p)
  have hP : 0 ≤ P := div_nonneg (cantorWindowConstant_pos hq1 r rt).le
    (cantorWindowCoefficient_pos hq0 hc hct r).le
  have hZ : 0 ≤ Z := by
    dsimp only [Z, cantorChangeScaleCoefficient]
    have hρ := (cantorGapScale_pos hq1).le
    positivity
  have hsumY : (∑ j : Fin k, ((R j).card : ℝ) ^ p) ≤ G := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((R j).card : ℝ) ^ p)]
    exact scaledCantorStop_prefix_power_sum hq0.le hq1 s hB hp
  have hsumZ : (∑ j : Fin k, ((R (j + 1)).card : ℝ) ^ p) ≤ G := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((R (j + 1)).card : ℝ) ^ p)]
    exact scaledCantorStop_shifted_power_sum hq0.le hq1 s hB hp
  have hY : (∑ j : Fin k, (cantorScaleParameter q c r ct rt (R j).card B)⁻¹) ≤
      P * G + k * (J * (B : ℝ) ^ (1 + r / rt)) := by
    calc
      _ ≤ ∑ j : Fin k, (P * ((R j).card : ℝ) ^ p + J * (B : ℝ) ^ (1 + r / rt)) := by
        apply Finset.sum_le_sum
        intro j _
        have hj := scaledCantorStop_before hq0.le hq1 s hB j.isLt
        change B < (R j).card at hj
        exact cantorScaleParameter_inv_le hq0 hq1 hc hct r rt (by omega) (by omega)
      _ = P * (∑ j : Fin k, ((R j).card : ℝ) ^ p) + k * (J * (B : ℝ) ^ (1 + r / rt)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsumY hP) (le_refl _)
  have hZsum : (∑ j : Fin k, cantorChangeScale q r ct rt (R (j + 1)).card) ≤ Z * G := by
    calc
      _ ≤ ∑ j : Fin k, Z * ((R (j + 1)).card : ℝ) ^ p := by
        apply Finset.sum_le_sum
        intro j _
        have hl := scaledCantorStop_change_card_lower hq0.le hq1 s hB hscale j.isLt
        have hn0 : (0 : ℝ) < (R (j + 1)).card := by
          have hρ := (cantorGapScale_pos hq1).le
          have hh : 0 ≤ cantorGapScale q * B / 2 := by positivity
          exact hh.trans_lt hl
        have hn : 1 ≤ (R (j + 1)).card := by exact_mod_cast hn0
        exact cantorChangeScale_polynomial hq1 hr hct hrt hn
      _ = Z * ∑ j : Fin k, ((R (j + 1)).card : ℝ) ^ p := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumZ hZ
  have hT := cantorTerminalScale_polynomial hq1 hr hrt (show 1 ≤ B by omega)
  simp only [Fintype.sum_sum_type, stoppedCantorScale, Fintype.sum_unique]
  change (∑ j : Fin k, (cantorScaleParameter q c r ct rt (R j).card B)⁻¹) +
    ((∑ j : Fin k, cantorChangeScale q r ct rt (R (j + 1)).card) + cantorTerminalScale q r rt B) ≤ _
  calc
    _ ≤ (P * G + k * (J * (B : ℝ) ^ (1 + r / rt))) +
        (Z * G + T * (B : ℝ) ^ (1 + r / rt)) := add_le_add hY (add_le_add hZsum hT)
    _ = _ := by dsimp only [P, Z, J, T, G, p, k]; ring

end
end PoetFormal
