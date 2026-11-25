import PoetFormal.CommonComponentRates

/-! # Vanishing of the Corollary 3.1 rate under the original growth conditions -/
open Filter Asymptotics
open scoped Topology
namespace PoetFormal
noncomputable section

theorem common_log_rate_tendsto_zero {p T : ℕ → ℕ} {ru rf rm : ℝ}
    (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hg : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent ru rf rm / 6))) :
    Tendsto (fun n => factorMaximumRate (T n) rf * Real.sqrt (Real.log (p n) / T n))
      atTop (𝓝 0) := by
  have hβ : poetDimensionExponent ru rf rm / 6 ≤ 1 / 6 := by
    have h := poetDimensionExponent_le_one hu hf hm
    linarith
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hT
  have hz : Tendsto (fun n => (T n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp ht
  apply squeeze_zero' ?_ ?_ hz
  · filter_upwards [hT.eventually (eventually_ge_atTop 1)] with n hn
    have hl : 0 ≤ Real.log (T n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    unfold factorMaximumRate
    positivity
  · filter_upwards [hg.eventuallyLE, hp.eventually (eventually_ge_atTop 1),
      hT.eventually (eventually_ge_atTop 1),
      factorMaximumRate_eventually_le_power hT rf (by norm_num : (0 : ℝ) < 1 / 12)]
      with n hg' hpn htn hfn
    have ht1 : (1 : ℝ) ≤ T n := by exact_mod_cast htn
    have ht0 : (0 : ℝ) < T n := lt_of_lt_of_le zero_lt_one ht1
    have hlp : 0 ≤ Real.log (p n : ℝ) := Real.log_nonneg (by exact_mod_cast hpn)
    have hlog : Real.log (p n : ℝ) ≤ (T n : ℝ) ^ (1 / 6 : ℝ) := by
      apply le_trans ?_ (Real.rpow_le_rpow_of_exponent_le ht1 hβ)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hlp,
        abs_of_nonneg (Real.rpow_nonneg ht0.le _)] using hg'
    have he : Real.sqrt ((T n : ℝ) ^ (1 / 6 : ℝ) / T n) = (T n : ℝ) ^ (-(5 / 12 : ℝ)) := by
      calc
        _ = Real.sqrt ((T n : ℝ) ^ ((1 / 6 : ℝ) - 1)) := by
          rw [Real.rpow_sub ht0, Real.rpow_one]
        _ = _ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
          norm_num
    have hs := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog ht0.le)
    rw [he] at hs
    have hh := mul_le_mul hfn hs (Real.sqrt_nonneg _)
      (Real.rpow_nonneg ht0.le (1 / 12 : ℝ))
    calc
      _ ≤ (T n : ℝ) ^ (1 / 12 : ℝ) * (T n : ℝ) ^ (-(5 / 12 : ℝ)) := hh
      _ = (T n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add ht0]; norm_num

theorem factor_quarter_rate_tendsto_zero {p T : ℕ → ℕ}
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2)) :
    Tendsto (fun n => (T n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p n : ℝ)) atTop (𝓝 0) := by
  have h := hTp.tendsto_div_nhds_zero.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)
  convert h using 1
  ext n
  rw [Real.div_rpow (Nat.cast_nonneg _) (sq_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
  norm_num

theorem commonComponentRate_tendsto_zero {p T : ℕ → ℕ} {ru rf rm : ℝ}
    (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hg : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent ru rf rm / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2)) :
    Tendsto (fun n => commonComponentRate (p n) (T n) rf) atTop (𝓝 0) := by
  simpa only [commonComponentRate, add_zero] using
    (common_log_rate_tendsto_zero hu hf hm hp hT hg).add (factor_quarter_rate_tendsto_zero hTp)

end
end PoetFormal
