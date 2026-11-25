import PoetFormal.OuterGaussianWindow

/-! # Source-derived Gaussian-scale confidence tails with a chosen block length

The only extra gate is an explicit deterministic sample-size inequality.
There is no assumed probability bound or supplied estimator error rate.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def outerSourceBlockLength (q c r ct : ℝ) (N : ℕ) (y : ℝ) : ℕ :=
  outerLogBlock r (outerBlockMultiplier c (ct * cantorGapScale q ^ r)) (y + Real.log N)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem outerSource_confidence_at_block {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 1 ≤ N) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2 * (A : ℝ) ^ (1 + r / rt) ≤ Real.sqrt N)
    (hY : y ≤ (A : ℝ) ^ r)
    (hmixBudget : 4 * (y + Real.log N) ≤ c * (A : ℝ) ^ r)
    (hclipBudget : 2 * (y + Real.log N) ≤ (ct * cantorGapScale q ^ r) * (A : ℝ) ^ r) :
    μ {ω | (2 + 4 * outerClipCoefficient q r rt + 2 * tailL4Budget ct rt) * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-y /
        (8 * cantorAmplitudeRateConstant q c r ct rt ^ 2 + 4 * cantorScaleRateConstant q c r ct rt)) +
        (32 * outerClipCoefficient q r rt + 9) * Real.exp (-y)) := by
  have ha : 0 ≤ r / rt := (div_pos hr hrt).le
  have hNA := outer_sample_gate hA (by linarith : 1 ≤ 1 + r / rt) hsize
  have hsize' : (A : ℝ) ^ (1 + r / rt) ≤ Real.sqrt N := by
    have := Real.rpow_nonneg (Nat.cast_nonneg A) (1 + r / rt)
    linarith
  have hK := (outerClipCoefficient_pos hq1 r rt).le
  have hD := tailL4Budget_nonneg ct rt
  have hC := outerSource_scale_constant_nonneg hq0 hq1 hc hr hct hrt hp
  have hV := sq_pos_of_pos (cantorAmplitudeRateConstant_pos (c := c) (ct := ct) hq1 hr hrt)
  have hx : 0 < outerGaussianRadius N y := lt_of_lt_of_le (by norm_num) (outerGaussianRadius_one_le hN hy)
  have hb := outer_remainder_bias_le hN hy hK hD hsize' hclipBudget
  have hsub : {ω | (2 + 4 * outerClipCoefficient q r rt + 2 * tailL4Budget ct rt) * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, X k ω|} ⊆
      {ω | 2 * outerGaussianRadius N y + 4 * outerClipCoefficient q r rt * (A : ℝ) ^ (1 + r / rt) +
      N * (2 * tailL4Budget ct rt * Real.exp (-(ct * cantorGapScale q ^ r) * (A : ℝ) ^ r / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} := by
    intro ω hω
    exact lt_of_le_of_lt hb hω
  have h := (measure_mono hsub).trans
    (outerSource_envelope_tail μ hs hX hzero hq0 hq1 hc hr hct hrt he hp htail hmix hA hNA hx)
  have hgauss := outer_gaussian_exponent_le hA hN hy hV hC hY hsize'
  have hpoly := outer_polynomial_loss_le hN hy hK hsize'
  have hmix' := outer_mixing_loss_absorbed hN (show 0 ≤ y by linarith) hmixBudget
  have hcl := (outer_clipping_losses_absorbed hN (show 0 ≤ y by linarith) hclipBudget).2
  have hcomb :
      (32 * outerClipCoefficient q r rt * (N : ℝ) ^ 2 * (A : ℝ) ^ (1 + r / rt) / outerGaussianRadius N y + 8 * N) *
        Real.exp (-c * (A : ℝ) ^ r) ≤ (32 * outerClipCoefficient q r rt + 8) * Real.exp (-y) := by
    apply (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans
    have h := mul_le_mul_of_nonneg_left hmix' (show 0 ≤ 32 * outerClipCoefficient q r rt + 8 by positivity)
    simpa only [mul_assoc] using h
  apply h.trans
  calc
    _ ≤ ENNReal.ofReal (4 * Real.exp (-y /
          (8 * cantorAmplitudeRateConstant q c r ct rt ^ 2 + 4 * cantorScaleRateConstant q c r ct rt)) +
          (32 * outerClipCoefficient q r rt + 8) * Real.exp (-y)) + ENNReal.ofReal (Real.exp (-y)) := by
      apply add_le_add
      · exact ENNReal.ofReal_le_ofReal (add_le_add
          (mul_le_mul_of_nonneg_left hgauss (by norm_num : (0 : ℝ) ≤ 4)) hcomb)
      · have hh := ENNReal.ofReal_le_ofReal hcl
        simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast] using hh
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
      congr 1
      ring

theorem outerSource_confidence_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2 * (outerSourceBlockLength q c r ct N y : ℝ) ^ (1 + r / rt) ≤ Real.sqrt N) :
    μ {ω | (2 + 4 * outerClipCoefficient q r rt + 2 * tailL4Budget ct rt) * outerGaussianRadius N y <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-y /
        (8 * cantorAmplitudeRateConstant q c r ct rt ^ 2 + 4 * cantorScaleRateConstant q c r ct rt)) +
        (32 * outerClipCoefficient q r rt + 9) * Real.exp (-y)) := by
  have hρ := cantorGapScale_pos hq1
  have hd : 0 < ct * cantorGapScale q ^ r := by positivity
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hA := outerLogBlock_pos hr (outerBlockMultiplier_one_le c (ct * cantorGapScale q ^ r))
    (show 1 ≤ y + Real.log N by linarith)
  obtain ⟨hY, hm, ht⟩ := outerLogBlock_budgets hc hd hr hN hy
  exact outerSource_confidence_at_block μ hs hX hzero hq0 hq1 hc hr hct hrt he hp htail hmix
    hA hN hy hsize hY hm ht

end
end PoetFormal
