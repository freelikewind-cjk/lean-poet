import PoetFormal.OuterSourceTail

open PoetFormal MeasureTheory

#print axioms canonicalTimes_card
#print axioms canonicalTimes_sum
#print axioms outerSourceClipLevel_pos
#print axioms outerSourceClipLevel_tail_lower
#print axioms outerSourceClipLevel_upper
#print axioms canonical_clipped_block
#print axioms outerSource_scale_nonneg
#print axioms outerSource_block_logLaplace
#print axioms outerSource_clipped_tail
#print axioms outerSource_original_tail

namespace OuterSourceExample
noncomputable section

theorem actual_times : canonicalTimes 4 = {0, 1, 2, 3} ∧
    (∑ k ∈ canonicalTimes 4, (k : ℝ) ^ 2) = 14 := by
  norm_num [canonicalTimes, Finset.range_add_one, Finset.sum_range_succ]
  decide

theorem empty_times : canonicalTimes 0 = ∅ := by simp [canonicalTimes]

theorem singleton_clip :
    outerSourceClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 1 1 1 1 1 = 9 / 8 := by
  unfold outerSourceClipLevel stoppedCantorClipLevel
  simp only [Nat.zero_min, scaledCantorRemainder, scaledCantorDepths, canonicalTimes_card]
  have hB : 1 ≤ cantorLogTerminal (1 / 2) 1 (cantorLogMultiplier (1 / 2) 1 1 1 1) 1 :=
    le_trans (by norm_num) (cantorLogTerminal_eight_le _ _ _ _)
  rw [(cantorDepthAtScale_zero_iff _ _ _).mpr hB]
  norm_num [geometricCantorClipLevel, cantorGapTarget, cantorGapScale]

theorem actual_centered_block :
    clippedFiniteSum (Measure.dirac (0 : ℝ)) (fun z ω => ((z : ℝ) + 1) * ω) (1 / 2)
        (canonicalTimes 4) 1 = 2 ∧
    clippedFiniteSum (Measure.dirac (0 : ℝ)) (fun z ω => ((z : ℝ) + 1) * ω) (1 / 2)
        (canonicalTimes 4) (-1) = -2 := by
  norm_num [clippedFiniteSum, centeredClippedProcess, canonicalTimes, Finset.sum_range_succ, centeredClip,
    realClip, integral_dirac]

theorem clipping_bounds_all_sizes (A : ℕ) :
    1 + (A : ℝ) / 16 ≤ outerSourceClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 1 1 1 1 A ∧
    outerSourceClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 1 1 1 1 A ≤ 1 + (A : ℝ) / 8 := by
  constructor
  · have h := outerSourceClipLevel_tail_lower (q := 1 / 2) (r := 1) (rt := 1)
      (by norm_num) (by norm_num) 1 1 (by norm_num) (by norm_num) A
    norm_num [cantorGapScale] at h
    simpa only [div_eq_mul_inv, mul_comm (A : ℝ), one_mul] using h
  · have h := outerSourceClipLevel_upper (q := 1 / 2) (r := 1) (rt := 1)
      (by norm_num) (by norm_num) 1 1 (by norm_num) (by norm_num) A
    norm_num [cantorGapScale] at h
    simpa only [div_eq_mul_inv, mul_comm (A : ℝ), one_mul] using h

theorem nonzero_signed_window {C : ℝ} (hC : 0 ≤ C) :
    0 < 1 / (2 * (C + 1)) ∧
    |1 / (2 * (C + 1))| * C < 1 ∧ |-(1 / (2 * (C + 1)))| * C < 1 := by
  have hd : 0 < 2 * (C + 1) := by positivity
  have ht : 0 < 1 / (2 * (C + 1)) := div_pos (by norm_num) hd
  have hw : |1 / (2 * (C + 1))| * C < 1 := by
    rw [abs_of_pos ht]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    linarith
  exact ⟨ht, hw, by simpa only [abs_neg] using hw⟩

-- Every primitive source assumption remains explicit. This checks the whole
-- endpoint at the minimal block length with an actual terminal remainder.
theorem source_three_samples {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hz : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-x)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-(k : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    μ {ω | 2 * x + 9 / 4 + 3 * (2 * tailL4Budget 1 1 * Real.exp (-(9 / 16))) <
      |∑ k ∈ Finset.range 3, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-x ^ 2 /
        (16 * cantorAmplitudeRateConstant (1 / 2) 1 1 1 1 ^ 2 +
          4 * cantorScaleRateConstant (1 / 2) 1 1 1 1 * x)) +
        (36 / x + 8) * Real.exp (-1)) + 3 * ENNReal.ofReal (Real.exp (-(9 / 8))) := by
  have h := outerSource_original_tail μ hs hX hz (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa only [Real.rpow_one, neg_one_mul] using htail)
    (by simpa only [Real.rpow_one, neg_one_mul] using hmix) (A := 1) (N := 3) (by norm_num) (by norm_num) hx
  norm_num only [singleton_clip] at h
  norm_num at h
  exact h

#print axioms actual_times
#print axioms empty_times
#print axioms singleton_clip
#print axioms actual_centered_block
#print axioms clipping_bounds_all_sizes
#print axioms nonzero_signed_window
#print axioms source_three_samples

end
end OuterSourceExample
