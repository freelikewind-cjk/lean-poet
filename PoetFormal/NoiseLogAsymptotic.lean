import PoetFormal.NoiseLogTail

/-! # Vanishing whole-window noise budget and comparison with the original IC scale

The parameter gates are consequences of dimension growth. None is an extra
statistical assumption or an assumed estimator rate.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace PoetFormal
noncomputable section

theorem noiseLogHeight_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => noiseLogHeight (m n)) atTop atTop := by
  have h := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)
  exact tendsto_atTop_add_const_left _ _ h

theorem noiseLogOrder_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (noiseLogOrder (noiseLogHeight (m n)) : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun n => Nat.le_ceil (8 * noiseLogHeight (m n)))
  exact (noiseLogHeight_tendsto hm).const_mul_atTop (by norm_num)

theorem noiseLogLaplace_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => noiseLogLaplace (noiseLogOrder (noiseLogHeight (m n)))) atTop atTop := by
  exact (Real.tendsto_log_atTop.comp (noiseLogOrder_tendsto hm)).atTop_div_const (by norm_num)

theorem noiseLogRadius_height_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => noiseLogRadius (m n) / noiseLogHeight (m n)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => 9 * Real.exp 2 /
      noiseLogLaplace (noiseLogOrder (noiseLogHeight (m n)))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (noiseLogLaplace_tendsto hm)).const_mul (9 * Real.exp 2)
  apply squeeze_zero' ?_ ?_ hz
  · filter_upwards [hm.eventually_ge_atTop 1] with n hn
    have hH := noiseLogHeight_one_le hn
    have hl := noiseLogLaplace_pos (noiseLogOrder_two_le hH)
    unfold noiseLogRadius noiseMomentRadius
    positivity
  · filter_upwards [hm.eventually_ge_atTop 1] with n hn
    have hH := noiseLogHeight_one_le hn
    have hHpos : 0 < noiseLogHeight (m n) := by linarith
    have hl := noiseLogLaplace_pos (noiseLogOrder_two_le hH)
    have hk := (noiseLogOrder_bounds hH).2
    unfold noiseLogRadius noiseMomentRadius
    rw [div_le_iff₀ hHpos]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hl.le
    nlinarith only [mul_le_mul_of_nonneg_left hk (Real.exp_pos 2).le]

theorem noiseLogFailure_tendsto (S : FactorSourceParameters) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => noiseLogFailure S (m n)) atTop (𝓝 0) := by
  have hblock := logarithmic_block_fourth_gate hm (half_pos S.hr) (noiseGapMultiplier_one_le S.c)
  have hfirst : Tendsto (fun n =>
      18 * (noiseLogBlock S.c S.r (noiseLogHeight (m n)) : ℝ) ^ 4 * S.M / m n)
      atTop (𝓝 0) := by
    simpa only [noiseLogBlock,noiseLogHeight,div_eq_mul_inv,mul_assoc,mul_left_comm,
      mul_comm,mul_zero,zero_mul] using hblock.const_mul (18 * S.M)
  have hH := noiseLogHeight_tendsto hm
  have he₁ : Tendsto (fun n => Real.exp (-(6 * noiseLogHeight (m n)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hH.const_mul_atTop (by norm_num))
  have he₂ : Tendsto (fun n => Real.exp (-(24 * noiseLogHeight (m n) ^ 2))) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hH.const_mul_atTop (by norm_num : (0 : ℝ) < 24)))
    filter_upwards [hH.eventually_ge_atTop 1] with n hn
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (noiseLogHeight (m n) - 1)]
  simpa only [noiseLogFailure, zero_mul, mul_zero, zero_add, add_zero] using
    hfirst.add ((he₁.add (he₂.const_mul 4)).const_mul 2)

theorem noiseLogHeight_le_four_log_half {m : ℕ}
    (hlog : max 1 (2 * Real.log 2) ≤ Real.log (m : ℝ)) :
    noiseLogHeight m ≤ 4 * Real.log ((m : ℝ) / 2) := by
  have h₁ := (le_max_left 1 (2 * Real.log 2)).trans hlog
  have h₂ := (le_max_right 1 (2 * Real.log 2)).trans hlog
  have hm : (m : ℝ) ≠ 0 := by intro h; simp only [h,Real.log_zero] at h₁; linarith
  rw [Real.log_div hm (by norm_num)]
  unfold noiseLogHeight
  linarith

theorem noiseLogRadius_log_half_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => noiseLogRadius (m n) / Real.log ((m n : ℝ) / 2)) atTop (𝓝 0) := by
  have hmR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hlog := Real.tendsto_log_atTop.comp hmR
  have hhalf := Real.tendsto_log_atTop.comp (hmR.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hz : Tendsto (fun n => 4 * (noiseLogRadius (m n) / noiseLogHeight (m n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (noiseLogRadius_height_tendsto hm).const_mul 4
  apply squeeze_zero' ?_ ?_ hz
  · filter_upwards [hm.eventually_ge_atTop 1,hhalf.eventually_gt_atTop 0] with n hn hh
    change 0 < Real.log ((m n : ℝ) / 2) at hh
    have hH := noiseLogHeight_one_le hn
    have hl := noiseLogLaplace_pos (noiseLogOrder_two_le hH)
    unfold noiseLogRadius noiseMomentRadius
    positivity
  · filter_upwards [hm.eventually_ge_atTop 1,hhalf.eventually_gt_atTop 0,
      hlog.eventually_ge_atTop (max 1 (2 * Real.log 2))] with n hn hh hlogn
    change 0 < Real.log ((m n : ℝ) / 2) at hh
    have hH := noiseLogHeight_one_le hn
    have hHpos : 0 < noiseLogHeight (m n) := by linarith
    have hl := noiseLogLaplace_pos (noiseLogOrder_two_le hH)
    have hx : 0 ≤ noiseLogRadius (m n) := by unfold noiseLogRadius noiseMomentRadius; positivity
    have hb := mul_le_mul_of_nonneg_left (noiseLogHeight_le_four_log_half hlogn) hx
    rw [← mul_div_assoc, div_le_div_iff₀ hh hHpos]
    nlinarith only [hb]

theorem noiseLogThreshold_original_IC_eventually (S : FactorSourceParameters)
    {p T : ℕ → ℕ} (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, noiseLogThreshold S (min (p n) (T n)) ≤ ε * g n := by
  let m := fun n => min (p n) (T n)
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hp.eventually_ge_atTop b,hT.eventually_ge_atTop b] with n hn ht
    exact le_min hn ht
  have hhalf := Real.tendsto_log_atTop.comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hz : Tendsto (fun n => (S.temporal + 1) *
      (2 * noiseLogRadius (m n) + 1) / Real.log ((m n : ℝ) / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,add_mul,mul_assoc,one_mul,
      mul_zero,zero_add] using (((noiseLogRadius_log_half_tendsto hm).const_mul 2).add
      (tendsto_inv_atTop_zero.comp hhalf)).const_mul (S.temporal + 1)
  filter_upwards [hm.eventually_ge_atTop 2,hhalf.eventually_gt_atTop 0,
    hz.eventually_le_const hε] with n hn hh hbound
  change 0 < Real.log ((m n : ℝ) / 2) at hh
  have hmpos : (0 : ℝ) < m n := by exact_mod_cast (show 0 < m n by omega)
  have hglo := (poet_penalty_bounds hn (g n) (hg n)).2.2
  rw [← Nat.cast_min] at hglo
  have h := (div_le_iff₀ hh).mp hbound
  unfold noiseLogThreshold
  apply (div_le_iff₀ hmpos).mpr
  have h' := mul_le_mul_of_nonneg_left hglo hε.le
  dsimp only [m] at h h' ⊢
  nlinarith only [h,h']

end
end PoetFormal
