import PoetFormal.ClippingTail

/-! # Moments and tail integrals with an explicit multiplicative tail prefactor

No restriction at small positive thresholds is hidden by rescaling the tail
coefficient. The fourth moment is derived by layer cake under K exp(-c x^r).
-/

open MeasureTheory Set
open scoped ENNReal
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def prefactorTailL4 (K c r : ℝ) : ℝ := (K * tailFourthBudget c r) ^ (1 / 4 : ℝ)

theorem prefactorTailL4_nonneg {K : ℝ} (hK : 0 ≤ K) (c r : ℝ) :
    0 ≤ prefactorTailL4 K c r := Real.rpow_nonneg (mul_nonneg hK (tailFourthBudget_nonneg c r)) _

theorem fourth_moment_of_prefactor_tail {X : Ω → ℝ} (hX : Measurable X)
    {K c r : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    Integrable (fun ω => X ω ^ 4) μ ∧ (∫ ω, X ω ^ 4 ∂μ) ≤ K * tailFourthBudget c r := by
  have hn : 0 ≤ᵐ[μ] (fun ω => X ω ^ 4) := .of_forall fun _ => by positivity
  have hm : AEStronglyMeasurable (fun ω => X ω ^ 4) μ := (hX.pow_const 4).aestronglyMeasurable
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (f := fun ω => |X ω|) (g := fun s => 4 * s ^ 3)
    (.of_forall fun _ => abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hX.norm.aemeasurable)
    (fun t _ => (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; change 0 < s at hs; positivity)
  have hi (x : ℝ) : (∫ s : ℝ in 0..x, 4 * s ^ 3) = x ^ 4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  simp_rw [hi, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x => by
    rw [← abs_pow, abs_of_nonneg (by positivity)]] at hlayer
  have hb := (tailFourthBudget_integrable hc hr).const_mul K
  have hbnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun s : ℝ => K * (4 * s ^ 3 * Real.exp (-c * s ^ r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    positivity
  have hbound : (∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ) ≤ ENNReal.ofReal (K * tailFourthBudget c r) := by
    rw [hlayer, tailFourthBudget, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hb hbnn]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    calc
      _ ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r)) * ENNReal.ofReal (4 * s ^ 3) := by
        gcongr
        exact htail s hs
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hint : Integrable (fun ω => X ω ^ 4) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm hn).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (tailFourthBudget_nonneg c r))).mp hbound

theorem memLp_four_of_prefactor_tail {X : Ω → ℝ} (hX : Measurable X)
    {K c r : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    MemLp X 4 μ ∧ (eLpNorm X 4 μ).toReal ≤ prefactorTailL4 K c r := by
  obtain ⟨hint, hbound⟩ := fourth_moment_of_prefactor_tail hX hK hc hr htail
  have hpow : (fun ω => ‖X ω‖ ^ (4 : ℝ)) = (fun ω => X ω ^ 4) := by
    funext ω
    rw [Real.rpow_ofNat, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (show 0 ≤ X ω ^ 4 by positivity)]
  constructor
  · apply (integrable_norm_rpow_iff hX.aestronglyMeasurable (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mp
    simpa only [ENNReal.toReal_ofNat, hpow] using hint
  · rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hX.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    rw [hpow]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hbound (by norm_num)

variable [IsProbabilityMeasure μ]

theorem tail_abs_integral_of_prefactor_tail {X : Ω → ℝ} (hX : Measurable X)
    {K c r M : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (htail : ∀ s : ℝ, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    (∫ ω, {v | M < |X v|}.indicator (fun v => |X v|) ω ∂μ) ≤
      prefactorTailL4 K c r * Real.sqrt K * Real.exp (-c * M ^ r / 2) := by
  have h4 := memLp_four_of_prefactor_tail hX hK hc hr htail
  have hXa : Measurable (fun ω => |X ω|) := by simpa only [Real.norm_eq_abs] using hX.norm
  have h := integral_abs_indicator_le_sqrt (S := {ω | M < |X ω|}) (h4.1.mono_exponent (by norm_num))
    (measurableSet_lt measurable_const hXa)
  have hp : μ.real {ω | M < |X ω|} ≤ K * Real.exp (-c * M ^ r) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ K * Real.exp (-c * M ^ r))] using
      ENNReal.toReal_mono (by finiteness) (htail M hM)
  have hsqrt : Real.sqrt (μ.real {ω | M < |X ω|}) ≤ Real.sqrt K * Real.exp (-c * M ^ r / 2) := by
    apply (Real.sqrt_le_sqrt hp).trans_eq
    rw [Real.sqrt_mul hK]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hh := h.trans (mul_le_mul ((sqrt_second_moment_le_L4 h4.1).trans h4.2) hsqrt
    (Real.sqrt_nonneg _) (prefactorTailL4_nonneg hK c r))
  simpa only [mul_assoc] using hh

end
end PoetFormal
