import PoetFormal.CantorGapSchedule
import Mathlib.Data.Nat.Find

/-! # Minimal depth at a prescribed terminal scale

Choose the first depth with A ≤ B * 2^d. Above the stopping scale B, the
actual ratio A / 2^d lies in (B/2, B]. Rounding and depth budgets follow.
-/

namespace PoetFormal
noncomputable section

theorem exists_cantorDepthAtScale (A B : ℕ) (hB : 0 < B) :
    ∃ d : ℕ, A ≤ B * 2 ^ d := by
  refine ⟨A, (Nat.lt_two_pow_self.le).trans ?_⟩
  simpa using Nat.mul_le_mul_right (2 ^ A) (show 1 ≤ B by omega)

def cantorDepthAtScale (A B : ℕ) (hB : 0 < B) : ℕ :=
  Nat.find (exists_cantorDepthAtScale A B hB)

theorem cantorDepthAtScale_spec (A B : ℕ) (hB : 0 < B) :
    A ≤ B * 2 ^ cantorDepthAtScale A B hB :=
  Nat.find_spec (exists_cantorDepthAtScale A B hB)

theorem cantorDepthAtScale_min (A B : ℕ) (hB : 0 < B) {d : ℕ}
    (hd : d < cantorDepthAtScale A B hB) : B * 2 ^ d < A := by
  exact Nat.lt_of_not_ge (Nat.find_min (exists_cantorDepthAtScale A B hB) hd)

theorem cantorDepthAtScale_zero_iff (A B : ℕ) (hB : 0 < B) :
    cantorDepthAtScale A B hB = 0 ↔ A ≤ B := by
  constructor
  · intro h
    simpa [h] using cantorDepthAtScale_spec A B hB
  · intro h
    apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' (exists_cantorDepthAtScale A B hB) (by simpa using h)

theorem cantorDepthAtScale_pos {A B : ℕ} (hB : 0 < B) (hA : B < A) :
    0 < cantorDepthAtScale A B hB := by
  have h := cantorDepthAtScale_zero_iff A B hB
  omega

theorem cantorDepthAtScale_mono (B : ℕ) (hB : 0 < B) :
    Monotone (fun A => cantorDepthAtScale A B hB) := by
  intro A C hAC
  exact Nat.find_min' (exists_cantorDepthAtScale A B hB)
    (hAC.trans (cantorDepthAtScale_spec C B hB))

theorem cantorDepthAtScale_double_lt {A B : ℕ} (hB : 0 < B) (hA : B < A) :
    B * 2 ^ cantorDepthAtScale A B hB < 2 * A := by
  have hd := cantorDepthAtScale_pos hB hA
  have hprev := cantorDepthAtScale_min A B hB (show cantorDepthAtScale A B hB - 1 <
      cantorDepthAtScale A B hB by omega)
  have he : cantorDepthAtScale A B hB = (cantorDepthAtScale A B hB - 1) + 1 := by omega
  conv_lhs => rw [he, pow_succ]
  nlinarith only [hprev]

theorem cantorDepthAtScale_ratio {A B : ℕ} (hB : 0 < B) (hA : B < A) :
    (B : ℝ) / 2 < (A : ℝ) / (2 : ℝ) ^ cantorDepthAtScale A B hB ∧
      (A : ℝ) / (2 : ℝ) ^ cantorDepthAtScale A B hB ≤ B := by
  have hp : 0 < (2 : ℝ) ^ cantorDepthAtScale A B hB := by positivity
  have hspec : (A : ℝ) ≤ B * (2 : ℝ) ^ cantorDepthAtScale A B hB := by
    exact_mod_cast cantorDepthAtScale_spec A B hB
  have hmin : (B : ℝ) * (2 : ℝ) ^ cantorDepthAtScale A B hB < 2 * A := by
    exact_mod_cast cantorDepthAtScale_double_lt hB hA
  constructor
  · apply (lt_div_iff₀ hp).mpr
    linarith
  · exact (div_le_iff₀ hp).mpr hspec

theorem cantorDepthAtScale_budget {A B : ℕ} (hB : 8 ≤ B) (hA : B < A) :
    4 * 2 ^ cantorDepthAtScale A B (by omega) ≤ A := by
  have h := cantorDepthAtScale_double_lt (show 0 < B by omega) hA
  have hm := Nat.mul_le_mul_right (2 ^ cantorDepthAtScale A B (by omega)) hB
  omega

theorem cantorDepthAtScale_baseline {q : ℝ} (hq : q < 1)
    {A B : ℕ} (hB : 0 < B) (hA : B < A) (hscale : 4 ≤ cantorGapScale q * B) :
    2 ≤ cantorGapScale q * A / (2 : ℝ) ^ cantorDepthAtScale A B hB := by
  have h := (cantorDepthAtScale_ratio hB hA).1
  have hm := mul_lt_mul_of_pos_left h (cantorGapScale_pos hq)
  simp only [← mul_div_assoc] at hm
  linarith

end
end PoetFormal
