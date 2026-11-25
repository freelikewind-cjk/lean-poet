import PoetFormal.CantorAmplitudeTotals
import PoetFormal.StoppedCantorLaplace

/-! # Whole finite-block Laplace estimate with explicit total coefficients

Only A, B and the constructed stopping depth remain in the numerical bound.
Selecting B and proving the required outer concentration rate are separate.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def cantorScaleTotalBound (q c r ct rt : ℝ) (A B k : ℕ) : ℝ :=
  (cantorRootScaleCoefficient q c r ct rt + cantorChangeScaleCoefficient q r ct rt) *
      (A : ℝ) ^ (1 + r / rt - r) / (1 - (1 / 2 : ℝ) ^ (1 + r / rt - r)) +
    ((k : ℝ) * cantorLeafWindowConstant q r rt + cantorTerminalScaleCoefficient q r rt) *
      (B : ℝ) ^ (1 + r / rt)

theorem cantorAmplitudeTotalBound_pos {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr : 0 < r) (hrt : 0 < rt) (c : ℝ) {ct : ℝ} (hct : 0 < ct)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B) :
    0 < cantorAmplitudeTotalBound q c r ct rt s.card B := by
  have hpos := bernstein_amplitude_sum_pos (stoppedCantorAmplitude_pos hq0 hq1 s hB c r ct rt)
  exact hpos.trans_le (stoppedCantorAmplitude_total_le hq0 hq1 hr hrt c hct s hB hscale)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem stoppedCantor_quantitative_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    (ht : |t| * cantorScaleTotalBound q c r ct rt s.card B (scaledCantorStop hq0.le hq1 s hB) < 1) :
    blockLogLaplace μ
      (clippedFiniteSum μ X (stoppedCantorClipLevel hq0.le hq1 s hB r rt 0) s) t ≤
      (cantorAmplitudeTotalBound q c r ct rt s.card B) ^ 2 * t ^ 2 /
        (1 - |t| * cantorScaleTotalBound q c r ct rt s.card B (scaledCantorStop hq0.le hq1 s hB)) := by
  let C := cantorScaleTotalBound q c r ct rt s.card B (scaledCantorStop hq0.le hq1 s hB)
  let S := cantorAmplitudeTotalBound q c r ct rt s.card B
  have hC : (∑ i, stoppedCantorScale hq0.le hq1 s hB c r ct rt i) ≤ C :=
    stoppedCantorScale_sum_le hq0 hq1 hc hr hct hrt hp s hB hscale
  have hS : (∑ i, stoppedCantorAmplitude hq0.le hq1 s hB c r ct rt i) ≤ S :=
    stoppedCantorAmplitude_total_le hq0.le hq1 hr hrt c hct s hB hscale
  have hS0 : 0 ≤ ∑ i, stoppedCantorAmplitude hq0.le hq1 s hB c r ct rt i :=
    Finset.sum_nonneg (fun i _ => (stoppedCantorAmplitude_pos hq0.le hq1 s hB c r ct rt i).le)
  have hscaled := mul_le_mul_of_nonneg_left hC (abs_nonneg t)
  have hwindow : |t| * ∑ i, stoppedCantorScale hq0.le hq1 s hB c r ct rt i < 1 := hscaled.trans_lt ht
  have h := stoppedCantor_logLaplace_of_source μ hs hX hq0 hq1 hc hr hct hrt he htail hmix s hB hscale hwindow
  apply h.trans
  apply div_le_div₀ (mul_nonneg (sq_nonneg _) (sq_nonneg t))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hS 2) (sq_nonneg t))
    (show 0 < 1 - |t| * C by change |t| * C < 1 at ht; linarith)
  linarith only [hscaled]

end
end PoetFormal
