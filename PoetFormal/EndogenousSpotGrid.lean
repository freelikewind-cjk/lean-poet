import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Calendar grids, observation scales, and the factor gap used in the
common-risk nonidentification construction. -/

open Set

namespace PoetFormal.EndogenousSpotClock

noncomputable section

def nominalTime (n j : ℕ) : ℝ := (j : ℝ) / n

def jitter (n : ℕ) : ℝ := 1 / (4 * (n : ℝ)^3)

def tradeWindow (n j : ℕ) : Set ℝ :=
  Ioo (nominalTime n j) (nominalTime n j + jitter n)

theorem jitter_pos {n : ℕ} (hn : 0 < n) : 0 < jitter n := by
  unfold jitter
  positivity

theorem jitter_le_quarter_gap {n : ℕ} (hn : 0 < n) :
    jitter n ≤ 1 / (4 * (n : ℝ)) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hnr) hn0.le]
  have h3 : (n : ℝ) ≤ (n : ℝ)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hn0.le]
  unfold jitter
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem tradeWindow_open (n j : ℕ) : IsOpen (tradeWindow n j) := isOpen_Ioo

theorem tradeWindow_nonempty {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (tradeWindow n j).Nonempty :=
  Set.nonempty_Ioo.mpr (lt_add_of_pos_right _ (jitter_pos hn))

theorem nominalTime_succ (n j : ℕ) :
    nominalTime n (j+1) = nominalTime n j + (1 : ℝ) / n := by
  simp [nominalTime, add_div]

theorem nominalTime_in_day {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    nominalTime n j ∈ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn'.le, (div_le_one hn').mpr (by exact_mod_cast hj)⟩

theorem tradeWindow_in_day {n j : ℕ} (hn : 0 < n) (hj : j < n) {t : ℝ}
    (ht : t ∈ tradeWindow n j) : t ∈ Icc (0 : ℝ) 1 := by
  have hs := nominalTime_in_day hn (Nat.succ_le_of_lt hj)
  rw [nominalTime_succ] at hs
  have hb := jitter_le_quarter_gap hn
  have hv : 0 ≤ (1 : ℝ) / n := by positivity
  have hdiv : 1 / (4 * (n : ℝ)) = (1 / (n : ℝ)) / 4 := by ring
  exact ⟨(nominalTime_in_day hn hj.le).1.trans ht.1.le, by linarith [ht.2, hs.2]⟩

theorem gap_error_of_left_right_jitter {n j : ℕ} {a b : ℝ}
    (ha : a ∈ Icc (nominalTime n j) (nominalTime n j + jitter n))
    (hb : b ∈ Icc (nominalTime n (j+1)) (nominalTime n (j+1) + jitter n)) :
    |(b-a) - (1 : ℝ)/n| ≤ jitter n := by
  rw [nominalTime_succ] at hb
  exact abs_le.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩

theorem quasi_uniform_intervals {n j : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : a ∈ Icc (nominalTime n j) (nominalTime n j + jitter n))
    (hb : b ∈ Icc (nominalTime n (j+1)) (nominalTime n (j+1) + jitter n)) :
    3 / (4 * (n : ℝ)) ≤ b-a ∧ b-a ≤ 5 / (4 * (n : ℝ)) := by
  have hg := (gap_error_of_left_right_jitter ha hb).trans (jitter_le_quarter_gap hn)
  obtain ⟨hl, hu⟩ := abs_le.mp hg
  constructor <;> linarith [show 1 / (4 * (n : ℝ)) = (1 / (n : ℝ))/4 by ring,
    show 3 / (4 * (n : ℝ)) = 3 * (1 / (n : ℝ))/4 by ring,
    show 5 / (4 * (n : ℝ)) = 5 * (1 / (n : ℝ))/4 by ring]

def intradayWeight (t : ℝ) : ℝ := 4*t*(1-t)

theorem intradayWeight_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    intradayWeight t ∈ Icc (0 : ℝ) 1 := by
  unfold intradayWeight
  exact ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)],
    by nlinarith [sq_nonneg (2*t-1)]⟩

theorem positive_scale_envelopes {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : |s| ≤ 3) :
    (2 + intradayWeight t * s / 2) ∈ Icc (1 / 2 : ℝ) (7 / 2) ∧
    (2 - intradayWeight t * s / 2) ∈ Icc (1 / 2 : ℝ) (7 / 2) := by
  have hw := intradayWeight_bounds ht
  have hprod : |intradayWeight t * s| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg hw.1]
    calc
      _ ≤ (1 : ℝ) * 3 := mul_le_mul hw.2 hs (abs_nonneg _) zero_le_one
      _ = _ := by norm_num
  obtain ⟨lo, hi⟩ := abs_le.mp hprod
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem midpoint_covariance_gap :
    (1 + intradayWeight (1/2) / 4)^2 - 1 = 9/16 := by norm_num [intradayWeight]

end
end PoetFormal.EndogenousSpotClock
