import PoetFormal.StoppedCantorBudgets

/-! # Source-derived Laplace bound for the complete finite clipped block

All component budgets below are defined from the source constants and actual
remaining sets. Their geometric totals and the outer concentration argument
are separate: no final POET rate is asserted here.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem stoppedCantorComponent_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    (i : AdaptiveCantorIndex (scaledCantorStop hq0.le hq1 s hB)) (u : ℝ)
    (hu : |u| * stoppedCantorScale hq0.le hq1 s hB c r ct rt i < 1) :
    blockLogLaplace μ
      (adaptiveCantorComponent μ X s q (scaledCantorDepths s q B (by omega))
        (stoppedCantorClipLevel hq0.le hq1 s hB r rt) (scaledCantorStop hq0.le hq1 s hB) i) u ≤
      (stoppedCantorAmplitude hq0.le hq1 s hB c r ct rt i) ^ 2 * u ^ 2 := by
  have hraw : blockLogLaplace μ
      (adaptiveCantorComponent μ X s q (scaledCantorDepths s q B (by omega))
        (stoppedCantorClipLevel hq0.le hq1 s hB r rt) (scaledCantorStop hq0.le hq1 s hB) i) u ≤
      u ^ 2 * stoppedCantorVariance hq0.le hq1 s hB c r ct rt i := by
    rcases i with j | j | terminal
    · have hsize := scaledCantorStop_before hq0.le hq1 s hB j.isLt
      have hp := cantorScaleParameter_pos hq0 hq1 hc hct r rt
        (show 0 < (scaledCantorRemainder s q B (by omega) j).card by omega) (show 0 < B by omega)
      have hwindow : |u| ≤ cantorScaleParameter q c r ct rt
          (scaledCantorRemainder s q B (by omega) j).card B := by
        change |u| * (cantorScaleParameter q c r ct rt
          (scaledCantorRemainder s q B (by omega) j).card B)⁻¹ < 1 at hu
        rw [← div_eq_mul_inv] at hu
        exact ((div_lt_one hp).mp hu).le
      exact stoppedCantorPiece_logLaplace μ hs hX hq0 hq1 hc hr hct hrt he htail hmix s hB hscale j.isLt hwindow
    · let n := (scaledCantorRemainder s q B (by omega) (j + 1)).card
      have hρ := (cantorGapScale_pos hq1).le
      have hden : 0 < ct * (1 + cantorGapScale q * n) ^ r := by positivity
      have hwindow : 16 * |u| * n * (1 + 4 * (n : ℝ)) ^ (r / rt) ≤
          ct * (1 + cantorGapScale q * n) ^ r := by
        change |u| * ((16 * n * (1 + 4 * (n : ℝ)) ^ (r / rt)) /
          (ct * (1 + cantorGapScale q * n) ^ r)) < 1 at hu
        rw [← mul_div_assoc] at hu
        have h := (div_lt_one hden).mp hu
        nlinarith only [h]
      have h := stoppedCantorChange_logLaplace μ hX hq0.le hq1 hr hrt hct htail s hB hscale j.isLt hwindow
      dsimp only at h
      change _ ≤ u ^ 2 * cantorChangeVariance q r ct rt n
      apply h.trans_eq
      unfold cantorChangeVariance
      ring
    · have hwindow : |u| * (B * (2 * (1 + 2 * cantorGapScale q * B) ^ (r / rt))) ≤ 1 := hu.le
      exact stoppedCantorTerminal_logLaplace μ hs hX hq0.le hq1 hc hr hct hrt htail hmix s hB hwindow
  apply hraw.trans
  have h := mul_le_mul_of_nonneg_left (stoppedCantorAmplitude_sq_ge hq0.le hq1 s hB c r ct rt i)
    (sq_nonneg u)
  simpa only [mul_comm] using h

theorem stoppedCantor_logLaplace_of_source {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    (ht : |t| * ∑ i, stoppedCantorScale hq0.le hq1 s hB c r ct rt i < 1) :
    blockLogLaplace μ
      (clippedFiniteSum μ X (stoppedCantorClipLevel hq0.le hq1 s hB r rt 0) s) t ≤
      (∑ i, stoppedCantorAmplitude hq0.le hq1 s hB c r ct rt i) ^ 2 * t ^ 2 /
        (1 - |t| * ∑ i, stoppedCantorScale hq0.le hq1 s hB c r ct rt i) := by
  exact adaptiveCantor_bernstein_combination μ hX hq0.le hq1 s (scaledCantorDepths s q B (by omega))
    (fun j => (stoppedCantorClipLevel_pos hq0.le hq1 s hB r rt j).le)
    (stoppedCantorClipLevel_antitone hq0.le hq1 s hB hr hrt) (scaledCantorStop hq0.le hq1 s hB)
    (stoppedCantorAmplitude_pos hq0.le hq1 s hB c r ct rt)
    (stoppedCantorScale_nonneg hq0 hq1 s hB hc hct r rt)
    (stoppedCantorComponent_logLaplace μ hs hX hq0 hq1 hc hr hct hrt he htail hmix s hB hscale) ht

end
end PoetFormal
