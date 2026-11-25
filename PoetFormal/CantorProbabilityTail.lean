import PoetFormal.QuantitativeCantorLaplace
import PoetFormal.BernsteinTail
import PoetFormal.ClippingTransfer

/-! # Actual clipped and original finite-set probability tails

The original observations retain the centering bias and the union loss from
truncation. This is a single finite-block result, not the outer assembly.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

theorem cantorScaleTotalBound_nonneg_of_schedule {q c r ct rt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hp : 0 < 1 + r / rt - r) (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B)
    (hscale : 4 ≤ cantorGapScale q * B) :
    0 ≤ cantorScaleTotalBound q c r ct rt s.card B (scaledCantorStop hq0.le hq1 s hB) := by
  have hn : 0 ≤ ∑ i, stoppedCantorScale hq0.le hq1 s hB c r ct rt i :=
    Finset.sum_nonneg (fun i _ => stoppedCantorScale_nonneg hq0 hq1 s hB hc hct r rt i)
  exact hn.trans (stoppedCantorScale_sum_le hq0 hq1 hc hr hct hrt hp s hB hscale)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem original_finite_tail_of_clipped {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {ct rt M : ℝ} (hct : 0 < ct) (hrt : 0 < rt) (hM : 0 < M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (s : Finset ℤ) (x : ℝ) :
    μ {ω | x + s.card * (2 * tailL4Budget ct rt * Real.exp (-ct * M ^ rt / 2)) < |∑ z ∈ s, X z ω|} ≤
      μ {ω | x < |clippedFiniteSum μ X M s ω|} +
        s.card * ENNReal.ofReal (Real.exp (-ct * M ^ rt)) := by
  have he : processBlock X (fun i : Fin s.card => finiteTimeEmbedding s (i : ℕ)) =
      fun ω => ∑ z ∈ s, X z ω := by
    funext ω
    exact finiteTimeEmbedding_sum s (fun z => X z ω)
  have h := original_block_tail_of_clipped hX hzero hct hrt hM htail
    (fun i : Fin s.card => finiteTimeEmbedding s (i : ℕ)) x
  rw [he, ← clippedFiniteSum_asBlock] at h
  exact h

theorem stoppedCantor_clipped_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    {x : ℝ} (hx : 0 < x) :
    let M := stoppedCantorClipLevel hq0.le hq1 s hB r rt 0
    let S := cantorAmplitudeTotalBound q c r ct rt s.card B
    let C := cantorScaleTotalBound q c r ct rt s.card B (scaledCantorStop hq0.le hq1 s hB)
    μ {ω | x ≤ |clippedFiniteSum μ X M s ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (4 * S ^ 2 + 2 * C * x))) := by
  have hM := stoppedCantorClipLevel_pos hq0.le hq1 s hB r rt 0
  have hS := cantorAmplitudeTotalBound_pos hq0.le hq1 hr hrt c hct s hB hscale
  exact bounded_bernstein_abs_tail μ (clippedFiniteSum_measurable μ hX _ s)
    (.of_forall (clippedFiniteSum_abs_le μ X hM.le s)) (sq_pos_of_pos hS)
    (cantorScaleTotalBound_nonneg_of_schedule hq0 hq1 hc hr hct hrt hp s hB hscale)
    (fun t ht => stoppedCantor_quantitative_logLaplace μ hs hX hq0 hq1 hc hr hct hrt he hp htail hmix s hB hscale ht) hx

theorem stoppedCantor_original_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    {x : ℝ} (hx : 0 < x) :
    let M := stoppedCantorClipLevel hq0.le hq1 s hB r rt 0
    let S := cantorAmplitudeTotalBound q c r ct rt s.card B
    let C := cantorScaleTotalBound q c r ct rt s.card B (scaledCantorStop hq0.le hq1 s hB)
    μ {ω | x + s.card * (2 * tailL4Budget ct rt * Real.exp (-ct * M ^ rt / 2)) < |∑ z ∈ s, X z ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (4 * S ^ 2 + 2 * C * x))) +
        s.card * ENNReal.ofReal (Real.exp (-ct * M ^ rt)) := by
  have hM := stoppedCantorClipLevel_pos hq0.le hq1 s hB r rt 0
  have h := original_finite_tail_of_clipped μ hX hzero hct hrt hM htail s x
  apply h.trans
  apply add_le_add _ (le_refl _)
  have hsub : {ω | x < |clippedFiniteSum μ X
      (stoppedCantorClipLevel hq0.le hq1 s hB r rt 0) s ω|} ⊆
      {ω | x ≤ |clippedFiniteSum μ X
      (stoppedCantorClipLevel hq0.le hq1 s hB r rt 0) s ω|} :=
    by
      intro ω hω
      change x < |clippedFiniteSum μ X _ s ω| at hω
      change x ≤ |clippedFiniteSum μ X _ s ω|
      exact hω.le
  exact (measure_mono hsub).trans
    (stoppedCantor_clipped_tail μ hs hX hq0 hq1 hc hr hct hrt he hp htail hmix s hB hscale hx)

end
end PoetFormal
