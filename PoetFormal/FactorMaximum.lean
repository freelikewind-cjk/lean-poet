import PoetFormal.SourceProductRates

/-! # Uniform size of the true factors from their marginal tails

The finite union uses no temporal independence. The factor dimension is fixed,
while the observation window and probability space may vary.
-/
open MeasureTheory Filter
open scoped Topology
namespace PoetFormal
noncomputable section

def factorMaximumRate (T : ℕ) (rf : ℝ) : ℝ := Real.log (T : ℝ) ^ rf⁻¹

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K : ℕ} {S : FactorSourceParameters}

theorem factor_maximum_tail (G : FixedFactorSource Ω E μ p T K S)
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | ∃ t k, x < |G.factors ω t k|} ≤
      (T : ℝ) * K * Real.exp (-(x / S.bf) ^ S.rf) := by
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _t : Fin T, ∑ _k : Fin K, Real.exp (-(x / S.bf) ^ S.rf) := by
      apply Finset.sum_le_sum
      intro t _
      apply (measureReal_iUnion_fintype_le _).trans
      apply Finset.sum_le_sum
      intro k _
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (G.factor_tail k (t : ℤ) x hx)
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
      exact h
    _ = _ := by simp; ring

theorem factor_maximum_log_tail (G : FixedFactorSource Ω E μ p T K S)
    (hT : 1 < T) :
    μ.real {ω | ∃ t k,
      (S.bf * (2 : ℝ) ^ S.rf⁻¹) * factorMaximumRate T S.rf < |G.factors ω t k|} ≤
      (K : ℝ) / T := by
  have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := lt_trans zero_lt_one hT1
  have hlog : 0 < Real.log (T : ℝ) := Real.log_pos hT1
  have hx : 0 < S.bf * (2 * Real.log (T : ℝ)) ^ S.rf⁻¹ :=
    mul_pos S.hbf (Real.rpow_pos_of_pos (by positivity) _)
  have hr : (S.bf * (2 : ℝ) ^ S.rf⁻¹) * factorMaximumRate T S.rf =
      S.bf * (2 * Real.log (T : ℝ)) ^ S.rf⁻¹ := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hlog.le]
    simp only [factorMaximumRate, mul_assoc]
  have he : Real.exp (-(2 * Real.log (T : ℝ))) = 1 / (T : ℝ) ^ 2 := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log T = Real.log ((T : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hT0 _)]
    simp only [one_div]
  rw [hr]
  have h := G.factor_maximum_tail hx
  rw [mul_div_cancel_left₀ _ S.hbf.ne', Real.rpow_inv_rpow (by positivity) S.hrf.ne', he] at h
  convert h using 1
  field_simp

end FixedFactorSource

theorem FixedFactorSource.factor_maximum_isBigO
    {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hT : Tendsto T atTop atTop) :
    UniformEntryBigO μ (fun n => (G n).factors) (fun n => factorMaximumRate (T n) S.rf) := by
  have hi := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT)
  have hz : Tendsto (fun n => (K : ℝ) / T n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using hi.const_mul (K : ℝ)
  intro δ hδ
  refine ⟨S.bf * (2 : ℝ) ^ S.rf⁻¹, mul_pos S.hbf (by positivity), ?_⟩
  filter_upwards [hT.eventually (eventually_gt_atTop 1), hz.eventually_le_const hδ] with n hn hδn
  exact ((G n).factor_maximum_log_tail hn).trans hδn

end
end PoetFormal
