import PoetFormal.OuterSourceLaplace

/-! # Outer concentration with all block budgets derived from the source

The block length remains free. The original unbounded observations retain
their centering bias, terminal remainder and clipping probability loss.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem outerSource_clipped_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 2 * A ≤ N) {x : ℝ} (hx : 0 < x) :
    let M := outerSourceClipLevel hq0.le hq1 c r ct rt A
    let n := N / (2 * A)
    let R := N % (2 * A)
    μ.real {ω | 2 * x + R * (2 * M) ≤
      |∑ k ∈ Finset.range N, centeredClippedProcess μ X M k ω|} ≤
      4 * Real.exp (-x ^ 2 / (16 * (n : ℝ) * (cantorAmplitudeRateConstant q c r ct rt ^ 2 * A) +
        4 * (cantorScaleRateConstant q c r ct rt * (A : ℝ) ^ (1 + r / rt - r)) * x)) +
        (16 * (n : ℝ) ^ 2 * A * (2 * M) / x + 8 * n) * Real.exp (-c * (A : ℝ) ^ r) := by
  let M := outerSourceClipLevel hq0.le hq1 c r ct rt A
  have hM : 0 < M := outerSourceClipLevel_pos hq0.le hq1 c r ct rt A
  have hV : 0 < cantorAmplitudeRateConstant q c r ct rt ^ 2 * (A : ℝ) :=
    mul_pos (sq_pos_of_pos (cantorAmplitudeRateConstant_pos hq1 hr hrt)) (by exact_mod_cast hA)
  exact outer_blocks_tail_for_sample (centeredClippedProcess_stationary hs hX M)
    (fun z => centeredClip_measurable μ (hX z) M) (by positivity : 0 ≤ 2 * M)
    (fun z ω => centeredClip_abs_le μ hM.le ω)
    (fun z => centeredClip_integral_zero μ (hX z) hM.le)
    (fun k hk => (centeredClippedProcess_alpha_le X M k).trans (hmix k hk)) hA hN hV
    (outerSource_scale_nonneg hq0 hq1 hc hr hct hrt hp hA) hx
    (fun t ht => outerSource_block_logLaplace μ hs hX hq0 hq1 hc hr hct hrt he hp htail hmix hA ht)

theorem outerSource_original_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 2 * A ≤ N) {x : ℝ} (hx : 0 < x) :
    let M := outerSourceClipLevel hq0.le hq1 c r ct rt A
    let n := N / (2 * A)
    let R := N % (2 * A)
    μ {ω | 2 * x + R * (2 * M) +
      N * (2 * tailL4Budget ct rt * Real.exp (-ct * M ^ rt / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-x ^ 2 /
        (16 * (n : ℝ) * (cantorAmplitudeRateConstant q c r ct rt ^ 2 * A) +
        4 * (cantorScaleRateConstant q c r ct rt * (A : ℝ) ^ (1 + r / rt - r)) * x)) +
        (16 * (n : ℝ) ^ 2 * A * (2 * M) / x + 8 * n) * Real.exp (-c * (A : ℝ) ^ r)) +
        N * ENNReal.ofReal (Real.exp (-ct * M ^ rt)) := by
  let M := outerSourceClipLevel hq0.le hq1 c r ct rt A
  let z := 2 * x + (N % (2 * A) : ℕ) * (2 * M)
  have hM : 0 < M := outerSourceClipLevel_pos hq0.le hq1 c r ct rt A
  have h := original_finite_tail_of_clipped μ hX hzero hct hrt hM htail (canonicalTimes N) z
  simp only [canonicalTimes_card, canonicalTimes_sum] at h
  apply h.trans
  apply add_le_add _ (le_refl _)
  have hsub : {ω | z < |clippedFiniteSum μ X M (canonicalTimes N) ω|} ⊆
      {ω | z ≤ |∑ k ∈ Finset.range N, centeredClippedProcess μ X M k ω|} := by
    intro ω hω
    change z < |∑ k ∈ canonicalTimes N, centeredClip μ M (X k) ω| at hω
    rw [canonicalTimes_sum] at hω
    exact hω.le
  apply (measure_mono hsub).trans
  have hout := outerSource_clipped_tail μ hs hX hq0 hq1 hc hr hct hrt he hp htail hmix hA hN hx
  have hen := ENNReal.ofReal_le_ofReal hout
  rw [ofReal_measureReal] at hen
  exact hen

end
end PoetFormal
