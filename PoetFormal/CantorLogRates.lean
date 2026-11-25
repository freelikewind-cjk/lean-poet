import PoetFormal.CantorLogDecay
import PoetFormal.QuantitativeCantorLaplace

/-! # Sample-size-independent constants for the finite-block coefficients

The chosen terminal scale gives amplitude O(sqrt A) and Bernstein scale
O(A^(1+r/rt-r)). These remain finite-block estimates, not the outer theorem.
-/

namespace PoetFormal
noncomputable section

theorem cantor_geometric_denominator_pos {e : ℝ} (he : 0 < e) :
    0 < 1 - (1 / 2 : ℝ) ^ e := by
  have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) he
  linarith

def cantorAmplitudeRateConstant (q c r ct rt : ℝ) : ℝ :=
  Real.sqrt (cantorSourceVariance c r ct rt) / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) +
    cantorPieceAmplitudeCoefficient q r ct rt / (1 - (1 / 2 : ℝ) ^ (1 + r / rt)) +
    cantorChangeAmplitudeCoefficient r ct rt / (1 - (1 / 2 : ℝ) ^ (1 + r / rt / 2)) +
    (1 + 2 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ)))

theorem cantorAmplitudeTotalBound_log_rate {q c r ct rt : ℝ} (hq : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    {A : ℕ} (hA : 1 ≤ A) :
    cantorAmplitudeTotalBound q c r ct rt A
      (cantorLogTerminal q r (cantorLogMultiplier q c r ct rt) A) ≤
      cantorAmplitudeRateConstant q c r ct rt * (A : ℝ) ^ (1 / 2 : ℝ) := by
  have ha := div_pos hr hrt
  have hG := cantor_geometric_denominator_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have hGm := cantor_geometric_denominator_pos (show 0 < 1 + r / rt by linarith)
  have hGn := cantor_geometric_denominator_pos (show 0 < 1 + r / rt / 2 by linarith)
  have hρ := (cantorGapScale_pos hq).le
  have hY : 0 ≤ cantorPieceAmplitudeCoefficient q r ct rt := by
    unfold cantorPieceAmplitudeCoefficient
    positivity
  have hZ : 0 ≤ cantorChangeAmplitudeCoefficient r ct rt := by
    unfold cantorChangeAmplitudeCoefficient
    positivity
  have hy := mul_le_mul_of_nonneg_left (cantorLogTerminal_piece_absorption (rt := rt) hq hc hr hct hA) hY
  have hz := mul_le_mul_of_nonneg_left (cantorLogTerminal_change_absorption (c := c) (rt := rt) hq hr hct hA) hZ
  have hy' := div_le_div_of_nonneg_right hy hGm.le
  have hz' := div_le_div_of_nonneg_right hz hGn.le
  have hs := Real.one_le_rpow (show (1 : ℝ) ≤ A by exact_mod_cast hA)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrest : 0 ≤ cantorPieceAmplitudeCoefficient q r ct rt / (1 - (1 / 2 : ℝ) ^ (1 + r / rt)) +
      cantorChangeAmplitudeCoefficient r ct rt / (1 - (1 / 2 : ℝ) ^ (1 + r / rt / 2)) +
      (1 + 2 / (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))) := by positivity
  have hm := mul_le_mul_of_nonneg_left hs hrest
  unfold cantorAmplitudeTotalBound cantorAmplitudeRateConstant
  simp only [div_eq_mul_inv] at hy' hz' hm ⊢
  nlinarith only [hy', hz', hm]

theorem cantorAmplitudeRateConstant_pos {q c r ct rt : ℝ} (hq : q < 1)
    (hr : 0 < r) (hrt : 0 < rt) : 0 < cantorAmplitudeRateConstant q c r ct rt := by
  have ha := div_pos hr hrt
  have hG := cantor_geometric_denominator_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have hGm := cantor_geometric_denominator_pos (show 0 < 1 + r / rt by linarith)
  have hGn := cantor_geometric_denominator_pos (show 0 < 1 + r / rt / 2 by linarith)
  have hρ := (cantorGapScale_pos hq).le
  unfold cantorAmplitudeRateConstant cantorPieceAmplitudeCoefficient cantorChangeAmplitudeCoefficient
  positivity

def cantorLogPowerCoefficient (q r L m : ℝ) : ℝ :=
  (cantorTerminalBase q + 2) ^ m * L ^ (m / r)

theorem cantorLogTerminal_power_upper {r L m : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (hm : 0 ≤ m) (q : ℝ) {A : ℕ} (hA : 1 ≤ A) :
    (cantorLogTerminal q r L A : ℝ) ^ m ≤
      cantorLogPowerCoefficient q r L m * cantorLogSize A ^ (m / r) := by
  have hH := cantorLogSize_one_le hA
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (cantorLogTerminal_upper hr hL q hA) hm
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ L * cantorLogSize A),
    show 1 / r * m = m / r by ring,
    Real.mul_rpow (by positivity) (by positivity)] at h
  exact h.trans_eq (by unfold cantorLogPowerCoefficient; ring)

def cantorStoppingRateCoefficient (q r L m p J T : ℝ) : ℝ :=
  ((1 + 1 / Real.log 2) * J + T) * cantorLogPowerCoefficient q r L m *
    (1 + 1 / (p / (1 + m / r))) ^ (1 + m / r)

theorem cantorLogTerminal_stopping_rate {q r L m p J T : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hL : 1 ≤ L)
    (hm : 0 < m) (hp : 0 < p) (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (s : Finset ℤ) (hs : 1 ≤ s.card) :
    let B := cantorLogTerminal q r L s.card
    let hB := cantorLogTerminal_eight_le q r L s.card
    ((scaledCantorStop hq0 hq1 s hB : ℝ) * J + T) * (B : ℝ) ^ m ≤
      cantorStoppingRateCoefficient q r L m p J T * (s.card : ℝ) ^ p := by
  let B := cantorLogTerminal q r L s.card
  let hB := cantorLogTerminal_eight_le q r L s.card
  let H := cantorLogSize s.card
  let d := 1 + 1 / Real.log 2
  let K := cantorLogPowerCoefficient q r L m
  have hH : 1 ≤ H := cantorLogSize_one_le hs
  have hH0 : 0 < H := by linarith
  have hd : 0 < d := by dsimp only [d]; have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have hK : 0 ≤ K := by dsimp only [K, cantorLogPowerCoefficient]; positivity
  have hk := scaledCantorStop_log_bound hq0 hq1 s hs hB
  have hkJ := mul_le_mul_of_nonneg_right hk hJ
  have hTH := mul_le_mul_of_nonneg_left hH hT
  have hfirst : (scaledCantorStop hq0 hq1 s hB : ℝ) * J + T ≤ (d * J + T) * H := by
    dsimp only [H, d]
    nlinarith only [hkJ, hTH]
  have hpow : (B : ℝ) ^ m ≤ K * H ^ (m / r) := cantorLogTerminal_power_upper hr hL hm.le q hs
  have hmul := mul_le_mul hfirst hpow (Real.rpow_nonneg (Nat.cast_nonneg B) m)
    (show 0 ≤ (d * J + T) * H by positivity)
  have hb : 0 < 1 + m / r := by positivity
  have hlog := cantorLogSize_rpow_le hs hb hp
  have hlog' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (d * J + T) * K by positivity)
  have he : (d * J + T) * H * (K * H ^ (m / r)) = (d * J + T) * K * H ^ (1 + m / r) := by
    rw [Real.rpow_add hH0, Real.rpow_one]
    ring
  change ((scaledCantorStop hq0 hq1 s hB : ℝ) * J + T) * (B : ℝ) ^ m ≤ _
  apply (hmul.trans_eq he).trans
  exact hlog'.trans_eq (by unfold cantorStoppingRateCoefficient; dsimp only [d, K]; ring)

def cantorScaleRateConstant (q c r ct rt : ℝ) : ℝ :=
  (cantorRootScaleCoefficient q c r ct rt + cantorChangeScaleCoefficient q r ct rt) /
      (1 - (1 / 2 : ℝ) ^ (1 + r / rt - r)) +
    cantorStoppingRateCoefficient q r (cantorLogMultiplier q c r ct rt) (1 + r / rt)
      (1 + r / rt - r) (cantorLeafWindowConstant q r rt) (cantorTerminalScaleCoefficient q r rt)

theorem cantorScaleTotalBound_log_rate {q c r ct rt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt)
    (hp : 0 < 1 + r / rt - r) (s : Finset ℤ) (hs : 1 ≤ s.card) :
    let B := cantorLogTerminal q r (cantorLogMultiplier q c r ct rt) s.card
    let hB := cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) s.card
    cantorScaleTotalBound q c r ct rt s.card B (scaledCantorStop hq0.le hq1 s hB) ≤
      cantorScaleRateConstant q c r ct rt * (s.card : ℝ) ^ (1 + r / rt - r) := by
  have ha := div_pos hr hrt
  have hJ := (cantorLeafWindowConstant_pos hq1 r rt).le
  have hρ := (cantorGapScale_pos hq1).le
  have hT : 0 ≤ cantorTerminalScaleCoefficient q r rt := by unfold cantorTerminalScaleCoefficient; positivity
  have h := cantorLogTerminal_stopping_rate hq0.le hq1 hr
    (cantorLogMultiplier_one_le q c r ct rt) (show 0 < 1 + r / rt by linarith) hp hJ hT s hs
  dsimp only [cantorScaleTotalBound, cantorScaleRateConstant]
  calc
    _ ≤ (cantorRootScaleCoefficient q c r ct rt + cantorChangeScaleCoefficient q r ct rt) *
        (s.card : ℝ) ^ (1 + r / rt - r) / (1 - (1 / 2 : ℝ) ^ (1 + r / rt - r)) +
        cantorStoppingRateCoefficient q r (cantorLogMultiplier q c r ct rt) (1 + r / rt)
          (1 + r / rt - r) (cantorLeafWindowConstant q r rt) (cantorTerminalScaleCoefficient q r rt) *
          (s.card : ℝ) ^ (1 + r / rt - r) := add_le_add (le_refl _) h
    _ = _ := by ring

end
end PoetFormal
