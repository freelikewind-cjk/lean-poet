import PoetFormal.CantorRateTail
import PoetFormal.OuterBlockAssembly

/-! # Canonical clipped-block rate from the original source assumptions

The clipping level is computed from the actual canonical time set. The
single-block exponential-moment premise used by the outer assembly is proved
here, with fixed constants rather than supplied probabilistic budgets.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def canonicalTimes (A : ℕ) : Finset ℤ := (Finset.range A).image (fun k : ℕ => (k : ℤ))

@[simp] theorem canonicalTimes_card (A : ℕ) : (canonicalTimes A).card = A := by
  rw [canonicalTimes, Finset.card_image_of_injective _ (by
    intro a b h; change (a : ℤ) = b at h; exact_mod_cast h), Finset.card_range]

theorem canonicalTimes_sum (A : ℕ) (f : ℤ → ℝ) :
    (∑ z ∈ canonicalTimes A, f z) = ∑ k ∈ Finset.range A, f k := by
  exact Finset.sum_image (fun _ _ _ _ h => by exact_mod_cast h)

def outerSourceClipLevel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (c r ct rt : ℝ) (A : ℕ) : ℝ :=
  stoppedCantorClipLevel hq0 hq1 (canonicalTimes A)
    (cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) (canonicalTimes A).card) r rt 0

theorem outerSourceClipLevel_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (c r ct rt : ℝ) (A : ℕ) : 0 < outerSourceClipLevel hq0 hq1 c r ct rt A :=
  stoppedCantorClipLevel_pos hq0 hq1 _ _ r rt 0

theorem outerSourceClipLevel_tail_lower {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (c ct : ℝ) (hr : 0 < r) (hrt : 0 < rt) (A : ℕ) :
    (1 + cantorGapScale q * A) ^ r ≤ (outerSourceClipLevel hq0 hq1 c r ct rt A) ^ rt := by
  have h := stoppedCantorClipLevel_tail_lower hq0 hq1 (canonicalTimes A)
    (cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) (canonicalTimes A).card)
    hr hrt (j := 0) (Nat.zero_le _)
  simpa only [outerSourceClipLevel, scaledCantorRemainder, cantorRemainder, canonicalTimes_card] using h

theorem outerSourceClipLevel_upper {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (c ct : ℝ) (hr : 0 < r) (hrt : 0 < rt) (A : ℕ) :
    outerSourceClipLevel hq0 hq1 c r ct rt A ≤
      (1 + 2 * cantorGapScale q * A) ^ (r / rt) := by
  unfold outerSourceClipLevel
  rw [stoppedCantorClipLevel_eq hq0 hq1 _ _ r rt (Nat.zero_le _)]
  simp only [scaledCantorRemainder, canonicalTimes_card]
  apply Real.rpow_le_rpow
  · exact add_nonneg (by norm_num) (cantorGapTarget_nonneg hq0 hq1 A _ 0)
  · exact add_le_add (le_refl (1 : ℝ)) (cantorGapTarget_root_bounds hq1 A _).2
  · exact (div_pos hr hrt).le

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem canonical_clipped_block (X : ℤ → Ω → ℝ) (M : ℝ) (A : ℕ) :
    clippedFiniteSum μ X M (canonicalTimes A) =
      processBlock (centeredClippedProcess μ X M) (fun k : Fin A => (k : ℤ)) := by
  funext ω
  rw [clippedFiniteSum, canonicalTimes_sum]
  exact (Fin.sum_univ_eq_sum_range (fun k : ℕ => centeredClip μ M (X k) ω) A).symm

theorem outerSource_scale_nonneg {q c r ct rt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hp : 0 < 1 + r / rt - r) {A : ℕ} (hA : 0 < A) :
    0 ≤ cantorScaleRateConstant q c r ct rt * (A : ℝ) ^ (1 + r / rt - r) := by
  have hsize : 1 ≤ (canonicalTimes A).card := by rw [canonicalTimes_card]; omega
  exact (cantorScaleTotalBound_nonneg_of_schedule hq0 hq1 hc hr hct hrt hp (canonicalTimes A)
    (cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) _)
    (cantorLogTerminal_gap hq1 r (cantorLogMultiplier q c r ct rt) _)).trans
    (by simpa using cantorScaleTotalBound_log_rate hq0 hq1 hr hrt hp (canonicalTimes A) hsize)

theorem outerSource_block_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {A : ℕ} (hA : 0 < A) {t : ℝ}
    (ht : |t| * (cantorScaleRateConstant q c r ct rt * (A : ℝ) ^ (1 + r / rt - r)) < 1) :
    blockLogLaplace μ (processBlock
      (centeredClippedProcess μ X (outerSourceClipLevel hq0.le hq1 c r ct rt A))
      (fun k : Fin A => (k : ℤ))) t ≤
      (cantorAmplitudeRateConstant q c r ct rt ^ 2 * A) * t ^ 2 /
        (1 - |t| * (cantorScaleRateConstant q c r ct rt * (A : ℝ) ^ (1 + r / rt - r))) := by
  let s := canonicalTimes A
  let hB := cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) s.card
  have hsize : 1 ≤ s.card := by simp only [s, canonicalTimes_card]; omega
  have hC := cantorScaleTotalBound_log_rate (c := c) (ct := ct) hq0 hq1 hr hrt hp s hsize
  have hS := cantorAmplitudeTotalBound_sq_log_rate hq0 hq1 hc hr hct hrt s hsize
  have hscaled := mul_le_mul_of_nonneg_left hC (abs_nonneg t)
  have ht' : |t| * (cantorScaleRateConstant q c r ct rt * (s.card : ℝ) ^ (1 + r / rt - r)) < 1 := by
    simpa [s] using ht
  have h := stoppedCantor_quantitative_logLaplace μ hs hX hq0 hq1 hc hr hct hrt he hp
    htail hmix s hB (cantorLogTerminal_gap hq1 r (cantorLogMultiplier q c r ct rt) s.card)
    (hscaled.trans_lt ht')
  rw [← canonical_clipped_block μ]
  apply h.trans
  apply div_le_div₀ (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg A)) (sq_nonneg t))
    (by simpa [s] using mul_le_mul_of_nonneg_right hS (sq_nonneg t))
    (by linarith only [ht])
  simpa [s] using sub_le_sub_left hscaled 1

end
end PoetFormal
