import PoetFormal.CantorVarianceEnvelopes
import PoetFormal.CantorScaleTotals

/-! # Explicit total amplitude with decaying polynomial remainders -/

namespace PoetFormal
noncomputable section

def cantorAmplitudeTotalBound (q c r ct rt : ℝ) (A B : ℕ) : ℝ :=
  Real.sqrt (cantorSourceVariance c r ct rt) * (A : ℝ) ^ (1 / 2 : ℝ) /
      (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) +
    cantorPieceAmplitudeCoefficient q r ct rt * Real.exp (-cantorScaleDecay q c r ct B / 2) *
      (A : ℝ) ^ (1 + r / rt) / (1 - (1 / 2 : ℝ) ^ (1 + r / rt)) +
    cantorChangeAmplitudeCoefficient r ct rt * Real.exp (-cantorChangeCommonDecay q r ct B) *
      (A : ℝ) ^ (1 + r / rt / 2) / (1 - (1 / 2 : ℝ) ^ (1 + r / rt / 2)) +
    (1 + 2 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)))

theorem stoppedCantorAmplitude_total_le {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr : 0 < r) (hrt : 0 < rt) (c : ℝ) {ct : ℝ} (hct : 0 < ct)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B) :
    (∑ i, stoppedCantorAmplitude hq0 hq1 s hB c r ct rt i) ≤
      cantorAmplitudeTotalBound q c r ct rt s.card B := by
  let k := scaledCantorStop hq0 hq1 s hB
  let R := scaledCantorRemainder s q B (by omega)
  let a := r / rt
  let W := Real.sqrt (cantorSourceVariance c r ct rt)
  let Y := cantorPieceAmplitudeCoefficient q r ct rt * Real.exp (-cantorScaleDecay q c r ct B / 2)
  let Z := cantorChangeAmplitudeCoefficient r ct rt * Real.exp (-cantorChangeCommonDecay q r ct B)
  let Q (e : ℝ) := (s.card : ℝ) ^ e / (1 - (1 / 2 : ℝ) ^ e)
  let S (e : ℝ) := ∑ j : Fin k, ((R j).card : ℝ) ^ e
  let S' (e : ℝ) := ∑ j : Fin k, ((R (j + 1)).card : ℝ) ^ e
  have ha : 0 < a := div_pos hr hrt
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := by
    dsimp only [Y, cantorPieceAmplitudeCoefficient]
    have hρ := (cantorGapScale_pos hq1).le
    positivity
  have hZ : 0 ≤ Z := by dsimp only [Z, cantorChangeAmplitudeCoefficient]; positivity
  have hsum (e : ℝ) (he : 0 < e) : S e ≤ Q e := by
    dsimp only [S]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((R j).card : ℝ) ^ e)]
    exact scaledCantorStop_prefix_power_sum hq0 hq1 s hB he
  have hsum' (e : ℝ) (he : 0 < e) : S' e ≤ Q e := by
    dsimp only [S']
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((R (j + 1)).card : ℝ) ^ e)]
    exact scaledCantorStop_shifted_power_sum hq0 hq1 s hB he
  have hprincipal : S (1 / 2) + ((R k).card : ℝ) ^ (1 / 2 : ℝ) ≤ Q (1 / 2) := by
    have h := scaledCantorStop_power_sum hq0 hq1 s hB (e := 1 / 2) (by norm_num)
    rw [Finset.sum_range_succ] at h
    dsimp only [S]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((R j).card : ℝ) ^ (1 / 2 : ℝ))]
    exact h
  have hYsum : (∑ j : Fin k, Real.sqrt (cantorPieceVariance q c r ct rt (R j).card B)) ≤
      W * S (1 / 2) + Y * S (1 + a) := by
    calc
      _ ≤ ∑ j : Fin k, (W * ((R j).card : ℝ) ^ (1 / 2 : ℝ) + Y * ((R j).card : ℝ) ^ (1 + a)) := by
        apply Finset.sum_le_sum
        intro j _
        have hj := scaledCantorStop_before hq0 hq1 s hB j.isLt
        change B < (R j).card at hj
        have h := sqrt_cantorPieceVariance_le hq1 hr hrt c ct (B := B) (show 1 ≤ (R j).card by omega)
        apply h.trans_eq
        dsimp only [W, Y, a]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hZsum : (∑ j : Fin k, Real.sqrt (cantorChangeVariance q r ct rt (R (j + 1)).card)) ≤ Z * S' (1 + a / 2) := by
    calc
      _ ≤ ∑ j : Fin k, Z * ((R (j + 1)).card : ℝ) ^ (1 + a / 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hl := scaledCantorStop_change_card_lower hq0 hq1 s hB hscale j.isLt
        have hn : 1 ≤ (R (j + 1)).card := by
          have hρ := (cantorGapScale_pos hq1).le
          have hpos : (0 : ℝ) < (R (j + 1)).card :=
            (show 0 ≤ cantorGapScale q * B / 2 by positivity).trans_lt hl
          exact_mod_cast hpos
        have h := sqrt_cantorChangeVariance_le hq1 hr hct hrt hn hl.le
        apply h.trans_eq
        dsimp only [Z, a]
        ring
      _ = _ := by rw [← Finset.mul_sum]
  have hterminal : Real.sqrt ((R k).card * cantorSourceVariance c r ct rt) =
      W * ((R k).card : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
    exact mul_comm _ _
  have hraw : (∑ i, Real.sqrt (stoppedCantorVariance hq0 hq1 s hB c r ct rt i)) ≤
      W * Q (1 / 2) + Y * Q (1 + a) + Z * Q (1 + a / 2) := by
    simp only [Fintype.sum_sum_type, stoppedCantorVariance, Fintype.sum_unique]
    change (∑ j : Fin k, Real.sqrt (cantorPieceVariance q c r ct rt (R j).card B)) +
      ((∑ j : Fin k, Real.sqrt (cantorChangeVariance q r ct rt (R (j + 1)).card)) +
        Real.sqrt ((R k).card * cantorSourceVariance c r ct rt)) ≤ _
    rw [hterminal]
    calc
      _ ≤ (W * S (1 / 2) + Y * S (1 + a)) + (Z * S' (1 + a / 2) +
          W * ((R k).card : ℝ) ^ (1 / 2 : ℝ)) := add_le_add hYsum (add_le_add hZsum (le_refl _))
      _ = W * (S (1 / 2) + ((R k).card : ℝ) ^ (1 / 2 : ℝ)) + Y * S (1 + a) + Z * S' (1 + a / 2) := by ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hprincipal hW)
        (mul_le_mul_of_nonneg_left (hsum (1 + a) (by linarith)) hY))
        (mul_le_mul_of_nonneg_left (hsum' (1 + a / 2) (by linarith)) hZ)
  apply (stoppedCantorAmplitude_sum_le hq0 hq1 s hB c r ct rt).trans
  apply (add_le_add hraw (le_refl _)).trans_eq
  dsimp only [W, Y, Z, Q, a, cantorAmplitudeTotalBound]
  ring

end
end PoetFormal
