import PoetFormal.CantorLogarithmicScale
import PoetFormal.CantorAmplitudeTotals

/-! # A source-parameter choice absorbing both polynomial remainders -/

namespace PoetFormal
noncomputable section

def cantorPieceDecayCoefficient (q c r ct : ℝ) : ℝ :=
  min (ct * (cantorGapScale q / 2) ^ r / 8)
    (c * (cantorGapScale q / 4) ^ r / 4)

def cantorChangeDecayCoefficient (q r ct : ℝ) : ℝ :=
  ct * (cantorGapScale q ^ 2 / 2) ^ r / 8

def cantorLogMultiplier (q c r ct rt : ℝ) : ℝ :=
  max 1 (max ((1 + r / rt) / cantorPieceDecayCoefficient q c r ct)
    ((1 + r / rt / 2) / cantorChangeDecayCoefficient q r ct))

theorem cantorPieceDecayCoefficient_pos {q c ct : ℝ} (hq : q < 1)
    (hc : 0 < c) (hct : 0 < ct) (r : ℝ) : 0 < cantorPieceDecayCoefficient q c r ct := by
  have hρ := cantorGapScale_pos hq
  unfold cantorPieceDecayCoefficient
  apply lt_min <;> positivity

theorem cantorChangeDecayCoefficient_pos {q ct : ℝ} (hq : q < 1)
    (hct : 0 < ct) (r : ℝ) : 0 < cantorChangeDecayCoefficient q r ct := by
  have hρ := cantorGapScale_pos hq
  unfold cantorChangeDecayCoefficient
  positivity

theorem cantorLogMultiplier_one_le (q c r ct rt : ℝ) :
    1 ≤ cantorLogMultiplier q c r ct rt := le_max_left _ _

theorem cantorScaleDecay_polynomial_lower {q c r ct : ℝ} (hq : q < 1)
    (_hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (B : ℕ) :
    cantorPieceDecayCoefficient q c r ct * (B : ℝ) ^ r ≤
      cantorScaleDecay q c r ct B / 2 := by
  have hρ := (cantorGapScale_pos hq).le
  have hBr := Real.rpow_nonneg (Nat.cast_nonneg B) r
  have h1 := mul_le_mul_of_nonneg_right
    (min_le_left (ct * (cantorGapScale q / 2) ^ r / 8)
      (c * (cantorGapScale q / 4) ^ r / 4)) hBr
  have h2 := mul_le_mul_of_nonneg_right
    (min_le_right (ct * (cantorGapScale q / 2) ^ r / 8)
      (c * (cantorGapScale q / 4) ^ r / 4)) hBr
  have hp := Real.rpow_le_rpow
    (by positivity : 0 ≤ (cantorGapScale q / 2) * (B : ℝ))
    (show (cantorGapScale q / 2) * B ≤ 1 + cantorGapScale q * B / 2 by ring_nf; linarith)
    hr.le
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg B)] at hp
  have hp' := mul_le_mul_of_nonneg_left hp hct.le
  have he : (cantorGapScale q * B / 4) ^ r =
      (cantorGapScale q / 4) ^ r * (B : ℝ) ^ r := by
    rw [show cantorGapScale q * B / 4 = (cantorGapScale q / 4) * B by ring,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg B)]
  unfold cantorScaleDecay cantorPieceDecayCoefficient
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_min
  · nlinarith only [h1, hp']
  · rw [he]
    nlinarith only [h2]

theorem cantorChangeCommonDecay_eq (q r ct : ℝ) (B : ℕ) :
    cantorChangeCommonDecay q r ct B = cantorChangeDecayCoefficient q r ct * (B : ℝ) ^ r := by
  unfold cantorChangeCommonDecay cantorChangeDecayCoefficient
  rw [show cantorGapScale q ^ 2 * B / 2 = (cantorGapScale q ^ 2 / 2) * B by ring,
    Real.mul_rpow (by positivity) (Nat.cast_nonneg B)]
  ring

theorem exp_neg_mul_rpow_le_one {A : ℕ} (hA : 1 ≤ A) {E m : ℝ}
    (hE : m * Real.log A ≤ E) : Real.exp (-E) * (A : ℝ) ^ m ≤ 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  rw [Real.rpow_def_of_pos hA', ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  linarith

theorem cantorLogTerminal_piece_absorption {q c r ct rt : ℝ} (hq : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) {A : ℕ} (hA : 1 ≤ A) :
    Real.exp (-cantorScaleDecay q c r ct
      (cantorLogTerminal q r (cantorLogMultiplier q c r ct rt) A) / 2) *
      (A : ℝ) ^ (1 + r / rt) ≤ 1 := by
  let L := cantorLogMultiplier q c r ct rt
  let δ := cantorPieceDecayCoefficient q c r ct
  have hδ : 0 < δ := cantorPieceDecayCoefficient_pos hq hc hct r
  have hL : 1 ≤ L := cantorLogMultiplier_one_le q c r ct rt
  have hm : 1 + r / rt ≤ δ * L := by
    have h : (1 + r / rt) / δ ≤ L :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hh := (div_le_iff₀ hδ).mp h
    nlinarith only [hh]
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ A by exact_mod_cast hA)
  have hB := cantorLogTerminal_rpow_lower hr hL q hA
  have hBl : L * Real.log A ≤ (cantorLogTerminal q r L A : ℝ) ^ r := by
    dsimp only [cantorLogSize] at hB
    nlinarith only [hB, hL]
  have h1 := mul_le_mul_of_nonneg_right hm hlog
  have h2 := mul_le_mul_of_nonneg_left hBl hδ.le
  have h3 := cantorScaleDecay_polynomial_lower hq hc hr hct (cantorLogTerminal q r L A)
  have he : (1 + r / rt) * Real.log A ≤
      cantorScaleDecay q c r ct (cantorLogTerminal q r L A) / 2 := by
    dsimp only [δ] at h2
    nlinarith only [h1, h2, h3]
  simpa only [neg_div] using exp_neg_mul_rpow_le_one hA he

theorem cantorLogTerminal_change_absorption {q c r ct rt : ℝ} (hq : q < 1)
    (hr : 0 < r) (hct : 0 < ct) {A : ℕ} (hA : 1 ≤ A) :
    Real.exp (-cantorChangeCommonDecay q r ct
      (cantorLogTerminal q r (cantorLogMultiplier q c r ct rt) A)) *
      (A : ℝ) ^ (1 + r / rt / 2) ≤ 1 := by
  let L := cantorLogMultiplier q c r ct rt
  let δ := cantorChangeDecayCoefficient q r ct
  have hδ : 0 < δ := cantorChangeDecayCoefficient_pos hq hct r
  have hL : 1 ≤ L := cantorLogMultiplier_one_le q c r ct rt
  have hm : 1 + r / rt / 2 ≤ δ * L := by
    have h : (1 + r / rt / 2) / δ ≤ L :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hh := (div_le_iff₀ hδ).mp h
    nlinarith only [hh]
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ A by exact_mod_cast hA)
  have hB := cantorLogTerminal_rpow_lower hr hL q hA
  have hBl : L * Real.log A ≤ (cantorLogTerminal q r L A : ℝ) ^ r := by
    dsimp only [cantorLogSize] at hB
    nlinarith only [hB, hL]
  have h1 := mul_le_mul_of_nonneg_right hm hlog
  have h2 := mul_le_mul_of_nonneg_left hBl hδ.le
  apply exp_neg_mul_rpow_le_one hA
  rw [cantorChangeCommonDecay_eq]
  dsimp only [δ] at h1 h2
  nlinarith only [h1, h2]

end
end PoetFormal
