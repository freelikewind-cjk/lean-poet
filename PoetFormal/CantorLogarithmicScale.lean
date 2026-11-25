import PoetFormal.CantorStoppingSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-! # An explicit logarithmic terminal scale

All estimates hold for every positive sample size. Integer rounding, the
minimum admissible terminal scale, and the actual stopping depth are kept.
-/

namespace PoetFormal
noncomputable section

def cantorLogSize (A : ℕ) : ℝ := 1 + Real.log A

def cantorTerminalBase (q : ℝ) : ℕ := 8 + ⌈4 / cantorGapScale q⌉₊

def cantorLogTerminal (q r L : ℝ) (A : ℕ) : ℕ :=
  cantorTerminalBase q + ⌈(L * cantorLogSize A) ^ (1 / r)⌉₊

theorem cantorLogSize_one_le {A : ℕ} (hA : 1 ≤ A) : 1 ≤ cantorLogSize A := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ A by exact_mod_cast hA)
  dsimp only [cantorLogSize]
  linarith

theorem cantorLogTerminal_eight_le (q r L : ℝ) (A : ℕ) :
    8 ≤ cantorLogTerminal q r L A := by
  unfold cantorLogTerminal cantorTerminalBase
  omega

theorem cantorLogTerminal_gap {q : ℝ} (hq : q < 1) (r L : ℝ) (A : ℕ) :
    4 ≤ cantorGapScale q * cantorLogTerminal q r L A := by
  have hρ := cantorGapScale_pos hq
  have hc := Nat.le_ceil (4 / cantorGapScale q)
  have hb : (⌈4 / cantorGapScale q⌉₊ : ℝ) ≤ cantorLogTerminal q r L A := by
    exact_mod_cast (show ⌈4 / cantorGapScale q⌉₊ ≤ cantorLogTerminal q r L A by
      unfold cantorLogTerminal cantorTerminalBase
      omega)
  have h := (div_le_iff₀ hρ).mp (hc.trans hb)
  simpa only [mul_comm] using h

theorem cantorLogTerminal_rpow_lower {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (q : ℝ) {A : ℕ} (hA : 1 ≤ A) :
    L * cantorLogSize A ≤ (cantorLogTerminal q r L A : ℝ) ^ r := by
  have hH := cantorLogSize_one_le hA
  have hu : 0 ≤ L * cantorLogSize A := by positivity
  have hc : (L * cantorLogSize A) ^ (1 / r) ≤ (cantorLogTerminal q r L A : ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈(L * cantorLogSize A) ^ (1 / r)⌉₊ ≤ cantorLogTerminal q r L A by
      unfold cantorLogTerminal
      omega)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hu _) hc hr.le
  rw [← Real.rpow_mul hu, one_div_mul_cancel hr.ne', Real.rpow_one] at h
  exact h

theorem cantorLogTerminal_upper {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (q : ℝ) {A : ℕ} (hA : 1 ≤ A) :
    (cantorLogTerminal q r L A : ℝ) ≤
      (cantorTerminalBase q + 2) * (L * cantorLogSize A) ^ (1 / r) := by
  have hH := cantorLogSize_one_le hA
  have hu : 1 ≤ L * cantorLogSize A := by nlinarith
  have hv := Real.one_le_rpow hu (by positivity : 0 ≤ 1 / r)
  have hc := (Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0 ≤ L * cantorLogSize A) (1 / r))).le
  have hb : 0 ≤ (cantorTerminalBase q : ℝ) := Nat.cast_nonneg _
  unfold cantorLogTerminal
  push_cast
  nlinarith

theorem cantorDepthAtScale_log_bound {A B : ℕ} (hA : 1 ≤ A) (hB : 0 < B) :
    (cantorDepthAtScale A B hB : ℝ) ≤ Real.log A / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA := Real.log_nonneg (show (1 : ℝ) ≤ A by exact_mod_cast hA)
  by_cases hd : cantorDepthAtScale A B hB = 0
  · rw [hd, Nat.cast_zero]
    positivity
  · have hp := cantorDepthAtScale_min A B hB
      (show cantorDepthAtScale A B hB - 1 < cantorDepthAtScale A B hB by omega)
    have hp' : 2 ^ (cantorDepthAtScale A B hB - 1) < A := by
      have hb := Nat.mul_le_mul_right (2 ^ (cantorDepthAtScale A B hB - 1)) hB
      simpa using lt_of_le_of_lt hb hp
    have hpR : (2 : ℝ) ^ (cantorDepthAtScale A B hB - 1) < A := by exact_mod_cast hp'
    have hl := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ (cantorDepthAtScale A B hB - 1)) hpR
    rw [Real.log_pow] at hl
    have hd' : ((cantorDepthAtScale A B hB - 1 : ℕ) : ℝ) =
        (cantorDepthAtScale A B hB : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ cantorDepthAtScale A B hB by omega)]
      norm_num
    rw [hd'] at hl
    have hh := (lt_div_iff₀ hlog2).mpr hl
    linarith

theorem scaledCantorStop_log_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (hs : 1 ≤ s.card) {B : ℕ} (hB : 8 ≤ B) :
    (scaledCantorStop hq0 hq1 s hB : ℝ) ≤
      (1 + 1 / Real.log 2) * cantorLogSize s.card := by
  have hk : (scaledCantorStop hq0 hq1 s hB : ℝ) ≤
      cantorDepthAtScale s.card B (by omega) := by
    exact_mod_cast scaledCantorStop_le_depth hq0 hq1 s hB
  have hd := cantorDepthAtScale_log_bound hs (show 0 < B by omega)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ s.card by exact_mod_cast hs)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : 0 ≤ 1 / Real.log 2 := by positivity
  apply (hk.trans hd).trans
  dsimp only [cantorLogSize]
  simp only [div_eq_mul_inv] at *
  nlinarith

theorem cantorLogSize_rpow_le {A : ℕ} (hA : 1 ≤ A) {b p : ℝ}
    (hb : 0 < b) (hp : 0 < p) :
    cantorLogSize A ^ b ≤ (1 + 1 / (p / b)) ^ b * (A : ℝ) ^ p := by
  have hδ : 0 < p / b := div_pos hp hb
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hpow := Real.one_le_rpow hA' hδ.le
  have hlog := Real.log_le_rpow_div (Nat.cast_nonneg A) hδ
  have hH : cantorLogSize A ≤ (1 + 1 / (p / b)) * (A : ℝ) ^ (p / b) := by
    dsimp only [cantorLogSize]
    calc
      _ ≤ (A : ℝ) ^ (p / b) + (A : ℝ) ^ (p / b) / (p / b) := add_le_add hpow hlog
      _ = _ := by ring
  have h := Real.rpow_le_rpow (by linarith [cantorLogSize_one_le hA]) hH hb.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg A) _),
    ← Real.rpow_mul (Nat.cast_nonneg A), div_mul_cancel₀ p hb.ne'] at h
  exact h

end
end PoetFormal
