import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two nonnegative terms in the published rate already force the first
term of the relative-error upper bound to diverge when the sparsity radius
is bounded below and the bandwidth shrinks with exponent less than one half.
This concerns the numerical upper bound, not a lower bound on estimation error. -/

open Real Filter
open scoped Topology

namespace PoetFormal.EndogenousSpotRelativeRate

theorem relative_rate_lower {p w h δ z : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hh : 0 < h)
    (hz : √(w / (p*h)) + h^δ ≤ z) :
    4 * √w * h^(δ - 1/2 : ℝ) ≤ √p * z^2 := by
  have hd : 0 ≤ h^δ := Real.rpow_nonneg hh.le _
  have ha := Real.sqrt_nonneg (w/(p*h))
  have hprod : 4 * √(w/(p*h)) * h^δ ≤ z^2 := calc
    _ ≤ (√(w/(p*h)) + h^δ)^2 := by nlinarith [sq_nonneg (√(w/(p*h)) - h^δ)]
    _ ≤ z^2 := pow_le_pow_left₀ (add_nonneg ha hd) hz 2
  calc
    _ = √p * (4 * √(w/(p*h)) * h^δ) := by
      rw [Real.rpow_sub hh, ← Real.sqrt_eq_rpow, Real.sqrt_div hw, Real.sqrt_mul hp.le]
      field_simp [(Real.sqrt_pos.2 hp).ne', (Real.sqrt_pos.2 hh).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)

/-- The conclusion applies along every tuning sequence, independently of how
the dimension or the other nonnegative terms in the displayed rate vary. -/
theorem relative_rate_diverges {ι : Type*} (l : Filter ι) (p w h z : ι → ℝ)
    {δ w₀ : ℝ} (hδ : δ < 1/2) (hw₀ : 0 < w₀)
    (hband : Tendsto h l (𝓝[>] 0))
    (hp : ∀ᶠ i in l, 0 < p i) (hw : ∀ᶠ i in l, w₀ ≤ w i)
    (hz : ∀ᶠ i in l, √(w i / (p i * h i)) + (h i)^δ ≤ z i) :
    Tendsto (fun i => √(p i) * (z i)^2) l atTop := by
  have hpow : Tendsto (fun i => (h i)^(δ - 1/2 : ℝ)) l atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hδ)).comp hband
  have hlim := hpow.const_mul_atTop (show 0 < 4 * √w₀ by positivity)
  apply tendsto_atTop_mono' l _ hlim
  filter_upwards [hp, hw, hz, hband.eventually self_mem_nhdsWithin] with i hi hwi hzi hhi
  have hhi' : 0 < h i := hhi
  calc
    4 * √w₀ * (h i)^(δ-1/2 : ℝ) ≤ 4 * √(w i) * (h i)^(δ-1/2 : ℝ) := by
      gcongr
    _ ≤ _ := relative_rate_lower hi (hw₀.le.trans hwi) hhi' hzi

end PoetFormal.EndogenousSpotRelativeRate
