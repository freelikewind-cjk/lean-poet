import PoetFormal.SourceProductRates

/-! # A single fixed multiplier for source sample-product errors

Unlike O_P, this statement fixes the multiplier before requiring the failure
probability to tend to zero. It follows from the existing logarithmic tail.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace PoetFormal
noncomputable section

def UniformEntryFixedConfidence {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) {a b : ℕ → ℕ}
    (X : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ) (rate : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto (fun n => (μ n).real {ω | ∃ i j, C * rate n < |X n ω i j|}) atTop (𝓝 0)

theorem uniformEntryFixedConfidence_of_log_confidence
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {a b d N : ℕ → ℕ} (A : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ)
    (hd : Tendsto d atTop atTop) {C Q : ℝ} (hC : 0 < C) (hQ : 0 ≤ Q)
    (ht : ∀ᶠ n in atTop, μ n {ω | ∃ i j, C * Real.sqrt (Real.log (d n) / N n) < |A n ω i j|} ≤
      ENNReal.ofReal (Q / (d n : ℝ) ^ 2)) :
    UniformEntryFixedConfidence μ A (fun n => Real.sqrt (Real.log (d n) / N n)) := by
  have hi := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
  have hlim : Tendsto (fun n => Q / (d n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      (hi.pow 2).const_mul Q
  refine ⟨C,hC,squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim⟩
  filter_upwards [ht] with n hn
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ Q / (d n : ℝ) ^ 2)] at h

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem residual_products_fixed_confidence
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryFixedConfidence μ (fun n => sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n))
      (fun n => Real.sqrt (Real.log (p n) / T n)) := by
  let ct := (S.bu ^ S.ru)⁻¹
  let rt := poetProductTailExponent S.ru S.rf
  have hct : 0 < ct := inv_pos.mpr (Real.rpow_pos_of_pos S.hbu _)
  have hrt : 0 < rt := poetProductTailExponent_pos S.hru S.hrf
  have hex : 2 * rt ≤ S.ru := by have h := (poet_product_exponent_four_le S.hru S.hrf).1; change 4 * rt ≤ S.ru at h; linarith
  have ht := sampleProductError_log_confidence_eventually μ (fun n => (G n).Z)
    (fun n => (G n).u) (fun n => (G n).u) (fun n => (G n).stationary)
    (fun n => (G n).measurable_Z) (fun n => (G n).measurable_u) (fun n => (G n).measurable_u)
    hct hct S.hru S.hrf S.hr S.hc hex hex
    (fun n i z => source_tail_to_exp_tail S.hbu ((G n).residual_tail i z))
    (fun n i z => source_tail_to_exp_tail S.hbu ((G n).residual_tail i z))
    (fun n => (G n).mixing) hT hp (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl) hgrowth
  have hB : 0 < productLogMultiplier ct ct rt S.c S.r := lt_of_lt_of_le (by norm_num) (productLogMultiplier_one_le _ _ _ _ _)
  have hC := productConfidenceScale_pos ct ct rt
  have hK := productTailPrefactor_pos ct ct rt
  exact uniformEntryFixedConfidence_of_log_confidence μ _ hp (mul_pos hC (by positivity)) (by linarith : 0 ≤ 44 + productTailPrefactor ct ct rt) ht

theorem cross_products_fixed_confidence
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryFixedConfidence μ (fun n => sampleProductError (μ n) (G n).Z (G n).f (G n).u (T n))
      (fun n => Real.sqrt (Real.log (p n) / T n)) := by
  let cf := (S.bf ^ S.rf)⁻¹
  let cu := (S.bu ^ S.ru)⁻¹
  let rt := poetProductTailExponent S.ru S.rf
  have hcf : 0 < cf := inv_pos.mpr (Real.rpow_pos_of_pos S.hbf _)
  have hcu : 0 < cu := inv_pos.mpr (Real.rpow_pos_of_pos S.hbu _)
  have hrt : 0 < rt := poetProductTailExponent_pos S.hru S.hrf
  have hexu : 2 * rt ≤ S.ru := by have h := (poet_product_exponent_four_le S.hru S.hrf).1; change 4 * rt ≤ S.ru at h; linarith
  have hexf : 2 * rt ≤ S.rf := by have h := (poet_product_exponent_four_le S.hru S.hrf).2; change 4 * rt ≤ S.rf at h; linarith
  have ht := sampleProductError_log_confidence_eventually μ (fun n => (G n).Z)
    (fun n => (G n).f) (fun n => (G n).u) (fun n => (G n).stationary)
    (fun n => (G n).measurable_Z) (fun n => (G n).measurable_f) (fun n => (G n).measurable_u)
    hcf hcu S.hru S.hrf S.hr S.hc hexf hexu
    (fun n i z => source_tail_to_exp_tail S.hbf ((G n).factor_tail i z))
    (fun n i z => source_tail_to_exp_tail S.hbu ((G n).residual_tail i z))
    (fun n => (G n).mixing) hT hp (Eventually.of_forall fun n => (G n).hKp)
    (Eventually.of_forall fun _ => le_rfl) hgrowth
  have hB : 0 < productLogMultiplier cf cu rt S.c S.r := lt_of_lt_of_le (by norm_num) (productLogMultiplier_one_le _ _ _ _ _)
  have hC := productConfidenceScale_pos cf cu rt
  have hK := productTailPrefactor_pos cf cu rt
  exact uniformEntryFixedConfidence_of_log_confidence μ _ hp (mul_pos hC (by positivity)) (by linarith : 0 ≤ 44 + productTailPrefactor cf cu rt) ht

theorem factor_products_fixed_confidence
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryFixedConfidence μ (fun n => sampleProductError (μ n) (G n).Z (G n).f (G n).f (T n))
      (fun n => Real.sqrt (Real.log (p n) / T n)) := by
  let cf := (S.bf ^ S.rf)⁻¹
  let rt := poetProductTailExponent S.ru S.rf
  have hcf : 0 < cf := inv_pos.mpr (Real.rpow_pos_of_pos S.hbf _)
  have hrt : 0 < rt := poetProductTailExponent_pos S.hru S.hrf
  have hex : 2 * rt ≤ S.rf := by
    have h := (poet_product_exponent_four_le S.hru S.hrf).2
    change 4 * rt ≤ S.rf at h
    linarith
  have ht := sampleProductError_log_confidence_eventually μ (fun n => (G n).Z)
    (fun n => (G n).f) (fun n => (G n).f) (fun n => (G n).stationary)
    (fun n => (G n).measurable_Z) (fun n => (G n).measurable_f) (fun n => (G n).measurable_f)
    hcf hcf S.hru S.hrf S.hr S.hc hex hex
    (fun n i z => source_tail_to_exp_tail S.hbf ((G n).factor_tail i z))
    (fun n i z => source_tail_to_exp_tail S.hbf ((G n).factor_tail i z))
    (fun n => (G n).mixing) hT hp (Eventually.of_forall fun n => (G n).hKp)
    (Eventually.of_forall fun n => (G n).hKp) hgrowth
  have hB : 0 < productLogMultiplier cf cf rt S.c S.r :=
    lt_of_lt_of_le (by norm_num) (productLogMultiplier_one_le _ _ _ _ _)
  have hC := productConfidenceScale_pos cf cf rt
  have hQ := productTailPrefactor_pos cf cf rt
  exact uniformEntryFixedConfidence_of_log_confidence μ _ hp (mul_pos hC (by positivity))
    (by linarith : 0 ≤ 44 + productTailPrefactor cf cf rt) ht

end FixedFactorSource
end
end PoetFormal
