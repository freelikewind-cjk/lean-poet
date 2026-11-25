import PoetFormal.CantorLogRates
import PoetFormal.CantorProbabilityTail

/-! # Source-derived finite-block tails with fixed rate constants

No choice of terminal scale or stopping depth remains in the original-sum
conclusion. The outer concentration assembly and product-tail bridge remain
separate obligations.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

theorem bernstein_exp_mono {V C V' C' x : ℝ} (hV : 0 < V) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hv : V ≤ V') (hc : C ≤ C') :
    Real.exp (-x ^ 2 / (4 * V + 2 * C * x)) ≤
      Real.exp (-x ^ 2 / (4 * V' + 2 * C' * x)) := by
  apply Real.exp_le_exp.mpr
  have hd : 0 < 4 * V + 2 * C * x := by positivity
  have hcx := mul_le_mul_of_nonneg_right hc hx
  have hd' : 4 * V + 2 * C * x ≤ 4 * V' + 2 * C' * x := by linarith
  have h := neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) hd hd')
  simpa only [neg_div] using h

theorem cantorAmplitudeTotalBound_sq_log_rate {q c r ct rt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (s : Finset ℤ) (hs : 1 ≤ s.card) :
    (cantorAmplitudeTotalBound q c r ct rt s.card
      (cantorLogTerminal q r (cantorLogMultiplier q c r ct rt) s.card)) ^ 2 ≤
      (cantorAmplitudeRateConstant q c r ct rt) ^ 2 * s.card := by
  have hS := cantorAmplitudeTotalBound_pos hq0.le hq1 hr hrt c hct s
    (cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) s.card)
    (cantorLogTerminal_gap hq1 r (cantorLogMultiplier q c r ct rt) s.card)
  have h := cantorAmplitudeTotalBound_log_rate hq1 hc hr hct hrt hs
  have hsq := mul_self_le_mul_self hS.le h
  have he : ((s.card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = s.card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg s.card)]
    norm_num
  simpa only [← sq, mul_pow, he] using hsq

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem stoppedCantor_clipped_rate_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) (hsize : 1 ≤ s.card) {x : ℝ} (hx : 0 < x) :
    let hB := cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) s.card
    let M := stoppedCantorClipLevel hq0.le hq1 s hB r rt 0
    μ {ω | x ≤ |clippedFiniteSum μ X M s ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 /
        (4 * cantorAmplitudeRateConstant q c r ct rt ^ 2 * s.card +
          2 * cantorScaleRateConstant q c r ct rt * (s.card : ℝ) ^ (1 + r / rt - r) * x))) := by
  let hB := cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) s.card
  have hscale := cantorLogTerminal_gap hq1 r (cantorLogMultiplier q c r ct rt) s.card
  have h := stoppedCantor_clipped_tail μ hs hX hq0 hq1 hc hr hct hrt he hp htail hmix s hB hscale hx
  have hS := cantorAmplitudeTotalBound_pos hq0.le hq1 hr hrt c hct s hB hscale
  have hC := cantorScaleTotalBound_nonneg_of_schedule hq0 hq1 hc hr hct hrt hp s hB hscale
  have hm := bernstein_exp_mono (sq_pos_of_pos hS) hC hx.le
    (cantorAmplitudeTotalBound_sq_log_rate hq0 hq1 hc hr hct hrt s hsize)
    (cantorScaleTotalBound_log_rate hq0 hq1 hr hrt hp s hsize)
  apply h.trans
  apply mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal _) (by positivity : (0 : ENNReal) ≤ 2)
  simpa only [mul_assoc] using hm

theorem stoppedCantor_original_rate_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) (hsize : 1 ≤ s.card) {x : ℝ} (hx : 0 < x) :
    μ {ω | x + s.card * (2 * tailL4Budget ct rt *
      Real.exp (-ct * (1 + cantorGapScale q * s.card) ^ r / 2)) < |∑ z ∈ s, X z ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 /
        (4 * cantorAmplitudeRateConstant q c r ct rt ^ 2 * s.card +
          2 * cantorScaleRateConstant q c r ct rt * (s.card : ℝ) ^ (1 + r / rt - r) * x))) +
      s.card * ENNReal.ofReal (Real.exp (-ct * (1 + cantorGapScale q * s.card) ^ r)) := by
  let B := cantorLogTerminal q r (cantorLogMultiplier q c r ct rt) s.card
  let hB := cantorLogTerminal_eight_le q r (cantorLogMultiplier q c r ct rt) s.card
  let M := stoppedCantorClipLevel hq0.le hq1 s hB r rt 0
  have hM : 0 < M := stoppedCantorClipLevel_pos hq0.le hq1 s hB r rt 0
  have hclip : (1 + cantorGapScale q * s.card) ^ r ≤ M ^ rt := by
    have h := stoppedCantorClipLevel_tail_lower hq0.le hq1 s hB hr hrt (j := 0) (Nat.zero_le _)
    change (1 + cantorGapScale q * (scaledCantorRemainder s q B (by omega) 0).card) ^ r ≤ M ^ rt at h
    simpa only [show scaledCantorRemainder s q B (by omega) 0 = s from rfl] using h
  have hexp : Real.exp (-ct * M ^ rt) ≤ Real.exp (-ct * (1 + cantorGapScale q * s.card) ^ r) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hclip hct.le]
  have hexp2 : Real.exp (-ct * M ^ rt / 2) ≤ Real.exp (-ct * (1 + cantorGapScale q * s.card) ^ r / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hclip hct.le]
  have hbias := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ 2 * tailL4Budget ct rt by
      have := tailL4Budget_nonneg ct rt
      positivity)) (Nat.cast_nonneg s.card)
  have hsub : {ω | x + s.card * (2 * tailL4Budget ct rt *
        Real.exp (-ct * (1 + cantorGapScale q * s.card) ^ r / 2)) < |∑ z ∈ s, X z ω|} ⊆
      {ω | x + s.card * (2 * tailL4Budget ct rt * Real.exp (-ct * M ^ rt / 2)) < |∑ z ∈ s, X z ω|} := by
    intro ω hω
    change x + _ < |∑ z ∈ s, X z ω| at hω ⊢
    exact lt_of_le_of_lt (add_le_add (le_refl x) hbias) hω
  have h := (measure_mono hsub).trans (original_finite_tail_of_clipped μ hX hzero hct hrt hM htail s x)
  have hstrict : {ω | x < |clippedFiniteSum μ X M s ω|} ⊆ {ω | x ≤ |clippedFiniteSum μ X M s ω|} := by
    intro ω hω
    change x < |clippedFiniteSum μ X M s ω| at hω
    change x ≤ |clippedFiniteSum μ X M s ω|
    exact hω.le
  apply h.trans
  apply add_le_add
  · exact (measure_mono hstrict).trans
      (stoppedCantor_clipped_rate_tail μ hs hX hq0 hq1 hc hr hct hrt he hp htail hmix s hsize hx)
  · exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp) (by positivity)

end
end PoetFormal
