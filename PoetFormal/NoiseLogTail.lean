import PoetFormal.NoiseLogParameters

/-! # Whole-window source bound with all matrix moment parameters selected -/
open MeasureTheory
namespace PoetFormal
noncomputable section

def noiseLogRadius (m : ℕ) : ℝ :=
  noiseMomentRadius (noiseLogOrder (noiseLogHeight m))
    (noiseLogLaplace (noiseLogOrder (noiseLogHeight m)))

def noiseLogThreshold (S : FactorSourceParameters) (m : ℕ) : ℝ :=
  (S.temporal + 1) * (2 * noiseLogRadius m + 1) / m

def noiseLogFailure (S : FactorSourceParameters) (m : ℕ) : ℝ :=
  18 * (noiseLogBlock S.c S.r (noiseLogHeight m) : ℝ) ^ 4 * S.M / m +
    2 * (Real.exp (-(6 * noiseLogHeight m)) + 4 * Real.exp (-(24 * noiseLogHeight m ^ 2)))

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem noise_scale_logarithmic_tail (G : FixedFactorSource Ω E μ p T K S)
    (hcmp : max p T ≤ (min p T) ^ 2)
    (hgate : S.N ^ 2 ≤ (noiseLogOrder (noiseLogHeight (min p T)) : ℝ)) :
    μ.real {ω | noiseLogThreshold S (min p T) ≤ noiseSelectionScale (G.residuals ω)} ≤
      noiseLogFailure S (min p T) := by
  let m := min p T
  let H := noiseLogHeight m
  let b := noiseLogBlock S.c S.r H
  let k := noiseLogOrder H
  let l := noiseLogLaplace k
  let N := T / (2 * b)
  have hm : 0 < m := lt_min G.hp G.hT
  have hH : 1 ≤ H := noiseLogHeight_one_le hm
  have hb : 0 < b := noiseLogBlock_pos S.hr hH
  have hk2 : 2 ≤ k := noiseLogOrder_two_le hH
  have hk : 0 < k := by omega
  have hl : 0 < l := noiseLogLaplace_pos hk2
  have hx : 0 < noiseMomentRadius k l := noiseMomentRadius_pos hk hl
  have hNb : N * b ≤ T := by
    have h := Nat.div_mul_le_self T (2 * b)
    change T / (2 * b) * (2 * b) ≤ T at h
    dsimp only [N]
    nlinarith
  have hp2 : (p : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (le_max_left p T).trans hcmp
  have hT2 : (T : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (le_max_right p T).trans hcmp
  have hNle : (N : ℝ) ≤ T := by exact_mod_cast Nat.div_le_self T (2 * b)
  have hExp := square_dimension_le_exp_height hm
  have hbudget := noise_moment_budget_exponential S G.hp G.hT hNb hk hl
    (noise_log_radius_one_le hk2) (noise_log_mean_gate S.hN hk hgate) hH
    (hp2.trans hExp) ((hNle.trans hT2).trans hExp)
    (noiseLogOrder_bounds hH).1 (noiseLogOrder_bounds hH).2 (noiseLogBlock_gap S.hc S.hr hH)
  have h := (G.noise_scale_window_tail hb hl hx hk).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbudget (by norm_num : (0 : ℝ) ≤ 2)))
  simpa only [noiseLogThreshold,noiseLogFailure,noiseLogRadius,N,b,k,l,H,m,Nat.cast_min] using h

end FixedFactorSource
end
end PoetFormal
