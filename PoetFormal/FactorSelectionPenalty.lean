import PoetFormal.FactorSelection
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Original IC1 and IC2 penalties in the full joint dimension limit -/

open Filter
open scoped Topology
namespace PoetFormal
noncomputable section

theorem harmonic_dimension_bounds {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    1 ≤ min a c * ((a + c) / (a * c)) ∧
    (a + c) / (a * c) ≤ 2 / min a c ∧
    min a c / 2 ≤ (a * c) / (a + c) ∧ (a * c) / (a + c) ≤ min a c := by
  have hm : 0 < min a c := lt_min ha hc
  have hp : 0 < a * c := mul_pos ha hc
  have hs : 0 < a + c := add_pos ha hc
  have hlow : a * c ≤ min a c * (a + c) := by
    rcases le_total a c with h | h
    · rw [min_eq_left h]; nlinarith [sq_nonneg a]
    · rw [min_eq_right h]; nlinarith [sq_nonneg c]
  have hupp : min a c * (a + c) ≤ 2 * (a * c) := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left a c) hc.le
    have h2 := mul_le_mul_of_nonneg_right (min_le_right a c) ha.le
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hp]; simpa using hlow
  · rw [div_le_div_iff₀ hp hm]; nlinarith
  · rw [le_div_iff₀ hs]; nlinarith
  · rw [div_le_iff₀ hs]; nlinarith

/-- Both original penalties have the needed size. The common lower bound is
chosen to cover IC1 as well as IC2, including unequal dimensions. -/
theorem poet_penalty_bounds {p T : ℕ} (hm : 2 ≤ min p T)
    (g : ℝ) (hg : g = poetPenaltyIC1 p T ∨ g = poetPenaltyIC2 p T) :
    0 ≤ g ∧ g ≤ 2 * (Real.log (min p T : ℕ) / (min p T : ℕ)) ∧
    Real.log ((min p T : ℝ) / 2) ≤ (min p T : ℕ) * g := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (hm.trans (min_le_left p T)))
  have ht : 0 < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (hm.trans (min_le_right p T)))
  have hmreal : (2 : ℝ) ≤ (min p T : ℕ) := by exact_mod_cast hm
  have hb := harmonic_dimension_bounds hp ht
  rw [← Nat.cast_min] at hb
  let m : ℝ := (min p T : ℕ)
  let r : ℝ := ((p : ℝ) + T) / ((p : ℝ) * T)
  let h : ℝ := ((p : ℝ) * T) / ((p : ℝ) + T)
  have hr : 0 ≤ r := (div_pos (add_pos hp ht) (mul_pos hp ht)).le
  have hm2 : 1 ≤ m / 2 := by dsimp [m]; linarith
  have hlog0 : 0 ≤ Real.log (m / 2) := Real.log_nonneg hm2
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by dsimp [m]; linarith)
  have hlo : Real.log (m / 2) ≤ Real.log h := Real.log_le_log (by linarith) hb.2.2.1
  have hhi : Real.log h ≤ Real.log m := Real.log_le_log (by dsimp [h]; positivity) hb.2.2.2
  have hloghm : Real.log (m / 2) ≤ Real.log m := hlo.trans hhi
  have hmain (l : ℝ) (hl0 : 0 ≤ l) (hll : Real.log (m / 2) ≤ l)
      (hlu : l ≤ Real.log m) :
      0 ≤ r * l ∧ r * l ≤ 2 * (Real.log m / m) ∧
        Real.log (m / 2) ≤ m * (r * l) := by
    refine ⟨mul_nonneg hr hl0, ?_, ?_⟩
    · calc
        r * l ≤ r * Real.log m := mul_le_mul_of_nonneg_left hlu hr
        _ ≤ (2 / m) * Real.log m := mul_le_mul_of_nonneg_right hb.2.1 hlogm
        _ = _ := by ring
    · have hmul := mul_le_mul_of_nonneg_right hb.1 hl0
      nlinarith
  rcases hg with rfl | rfl
  · simpa only [m, r, h, poetPenaltyIC1, Nat.cast_min] using
      hmain (Real.log h) (hlog0.trans hlo) hlo hhi
  · simpa only [m, r, poetPenaltyIC2, Nat.cast_min] using
      hmain (Real.log m) hlogm hloghm le_rfl

/-- No restriction on the relative growth of p and T is introduced. -/
theorem poet_penalties_asymptotic {p T : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨
      g n = poetPenaltyIC2 (p n) (T n)) :
    Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun n => (min (p n) (T n) : ℕ) * g n) atTop atTop := by
  have hmn : Tendsto (fun n => min (p n) (T n)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hp.eventually_ge_atTop b, hT.eventually_ge_atTop b] with n hn ht
    exact le_min hn ht
  have hmr : Tendsto (fun n => (min (p n) (T n) : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_min] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hmn
  have hbounds : ∀ᶠ n in atTop, 0 ≤ g n ∧
      g n ≤ 2 * (Real.log (min (p n) (T n) : ℕ) / (min (p n) (T n) : ℕ)) ∧
      Real.log ((min (p n) (T n) : ℝ) / 2) ≤ (min (p n) (T n) : ℕ) * g n := by
    filter_upwards [hmn.eventually_ge_atTop 2] with n hn
    exact poet_penalty_bounds hn (g n) (hg n)
  have hzero := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hmr).const_mul 2
  have hinfty := Real.tendsto_log_atTop.comp (hmr.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  constructor
  · apply squeeze_zero' (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2.1)
    simpa only [Function.comp_def, id_eq, Nat.cast_min, mul_zero] using hzero
  · exact tendsto_atTop_mono' _ (hbounds.mono fun _ h => h.2.2) hinfty

end
end PoetFormal
