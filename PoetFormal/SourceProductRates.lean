import PoetFormal.ProductLogConfidence
import PoetFormal.FactorGramSampling

/-! # The three C.3 sample-product rates from primitive factor-source conditions

Uniform entry O_P is stated with its probability quantifiers, including the
existential entry event. K stays fixed; no estimated-factor rate is an input.
-/

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology
namespace PoetFormal
noncomputable section

def UniformEntryBigO {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) {a b : ℕ → ℕ}
    (A : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ) (rate : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, (μ n).real {ω | ∃ i j, C * rate n < |A n ω i j|} ≤ δ

theorem uniformEntryBigO_of_log_confidence
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {a b d N : ℕ → ℕ} (A : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ)
    (hd : Tendsto d atTop atTop) {C Q : ℝ} (hC : 0 < C) (hQ : 0 ≤ Q)
    (ht : ∀ᶠ n in atTop, μ n {ω | ∃ i j, C * Real.sqrt (Real.log (d n) / N n) < |A n ω i j|} ≤
      ENNReal.ofReal (Q / (d n : ℝ) ^ 2)) :
    UniformEntryBigO μ A (fun n => Real.sqrt (Real.log (d n) / N n)) := by
  have hi := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
  have hlim : Tendsto (fun n => Q / (d n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hi.pow 2).const_mul Q
  intro δ hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht, hlim.eventually_le_const hδ] with n hn hb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Q / (d n : ℝ) ^ 2)] at hreal
  exact hreal.trans hb

theorem matrix_entry_abs_le_frobenius {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (i : Fin a) (j : Fin b) : |A i j| ≤ matrixFrobenius A := by
  apply (sq_le_sq₀ (abs_nonneg _) (matrixFrobenius_nonneg _)).mp
  rw [sq_abs, matrixFrobenius_sq]
  exact (Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (A k l))) (Finset.mem_univ i))

namespace FixedFactorSource
theorem cross_sample_product_error_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}
    (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) (i : Fin K) (j : Fin p) :
    sampleProductError μ G.Z G.f G.u T ω i j =
      (∑ t : Fin T, G.f i (G.Z (t : ℤ) ω) * G.u j (G.Z (t : ℤ) ω)) / T := by
  rw [sampleProductError_eq μ G.Z G.f G.u G.stationary G.measurable_Z G.measurable_f G.measurable_u G.hT,
    G.cross_moment, sub_zero]

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem factor_products_uniform_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S) :
    UniformEntryBigO μ (fun n => sampleProductError (μ n) (G n).Z (G n).f (G n).f (T n))
      (fun n => 1 / Real.sqrt (T n : ℝ)) := by
  intro δ hδ
  obtain ⟨C, hC, ht⟩ := factor_gram_error_isBigO μ G δ hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht] with n hn
  apply (measureReal_mono (μ := μ n) (s₂ := {ω | C * (1 / Real.sqrt (T n : ℝ)) < |(G n).factorGramError ω|}) ?_).trans hn
  rintro ω ⟨i, j, hij⟩
  change C * (1 / Real.sqrt (T n : ℝ)) < |(G n).factorGramError ω|
  have h := matrix_entry_abs_le_frobenius (sampleProductError (μ n) (G n).Z (G n).f (G n).f (T n) ω) i j
  rw [(G n).factor_gram_product_error_eq] at h hij
  exact hij.trans_le (h.trans (le_abs_self _))

theorem residual_products_uniform_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryBigO μ (fun n => sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n))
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
  exact uniformEntryBigO_of_log_confidence μ _ hp (mul_pos hC (by positivity)) (by linarith : 0 ≤ 44 + productTailPrefactor ct ct rt) ht

theorem cross_products_uniform_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryBigO μ (fun n => sampleProductError (μ n) (G n).Z (G n).f (G n).u (T n))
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
  exact uniformEntryBigO_of_log_confidence μ _ hp (mul_pos hC (by positivity)) (by linarith : 0 ≤ 44 + productTailPrefactor cf cu rt) ht

theorem raw_cross_products_uniform_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryBigO μ (fun n ω => Matrix.of fun i j =>
      (∑ t : Fin (T n), (G n).f i ((G n).Z (t : ℤ) ω) * (G n).u j ((G n).Z (t : ℤ) ω)) / T n)
      (fun n => Real.sqrt (Real.log (p n) / T n)) := by
  have he (n : ℕ) : sampleProductError (μ n) (G n).Z (G n).f (G n).u (T n) =
      (fun ω => Matrix.of fun i j =>
        (∑ t : Fin (T n), (G n).f i ((G n).Z (t : ℤ) ω) * (G n).u j ((G n).Z (t : ℤ) ω)) / T n) := by
    funext ω
    ext i j
    exact (G n).cross_sample_product_error_eq ω i j
  simpa only [he] using cross_products_uniform_isBigO μ G hp hT hgrowth

end FixedFactorSource
end
end PoetFormal
