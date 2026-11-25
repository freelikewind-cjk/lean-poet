import PoetFormal.ClippedLaplace

/-! # One recursive split with a change of clipping level

The parent and both children are actual sums of observations. The two errors
retain their exponential envelopes: no choice of gaps, levels or absorption
of these errors is assumed to have been established here.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def clippedLevelError (c r M N : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (t ^ 2 * (n * (2 * M)) * Real.exp (|t| * (n * (2 * M)))) *
    (n * (4 * tailL4Budget c r * Real.exp (-c * N ^ r / 2)))

def clippedSeparationError (c r M : ℝ) (gap m n : ℕ) (t : ℝ) : ℝ :=
  4 * Real.exp (-c * (gap : ℝ) ^ r) * t ^ 2 * (m * (2 * M)) * (n * (2 * M)) *
    Real.exp (|t| * (m * (2 * M) + n * (2 * M)))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem clipped_block_split_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {c r ct rt M N : ℝ} (hct : 0 < ct) (hrt : 0 < rt) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {m n gap : ℕ} (hgap : 0 < gap) (left : Fin m → ℤ) (right : Fin n → ℤ) (cut : ℤ)
    (hl : ∀ i, left i ≤ cut) (hr : ∀ j, cut + gap ≤ right j) (t : ℝ) :
    blockLogLaplace μ (fun ω =>
      processBlock (centeredClippedProcess μ X M) left ω +
      processBlock (centeredClippedProcess μ X M) right ω) t ≤
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X N) left) t +
      blockLogLaplace μ (processBlock (centeredClippedProcess μ X N) right) t +
      clippedLevelError ct rt M N m t + clippedLevelError ct rt M N n t +
      clippedSeparationError c r M gap m n t := by
  have hM := hN.le.trans hNM
  have hb s : ∀ᵐ ω ∂μ, |centeredClip μ M (X s) ω| ≤ 2 * M :=
    .of_forall fun ω => centeredClip_abs_le μ hM ω
  have ha := (centeredClippedProcess_alpha_le (μ := μ) X M (gap : ℤ)).trans (hmix gap hgap)
  have hsplit := stationary_block_logLaplace_mixing_error
    (centeredClippedProcess_stationary hs hX M)
    (fun s => centeredClip_measurable μ (hX s) M) hb
    (fun s => centeredClip_integral_zero μ (hX s) hM) left right cut gap hl hr ha t
  have hleft := centeredClippedBlock_logLaplace_change hX hct hrt hN hNM htail left t
  have hright := centeredClippedBlock_logLaplace_change hX hct hrt hN hNM htail right t
  have hs' := (le_abs_self _).trans hsplit
  have hl' := (le_abs_self _).trans hleft
  have hr' := (le_abs_self _).trans hright
  change _ ≤ clippedSeparationError c r M gap m n t at hs'
  change _ ≤ clippedLevelError ct rt M N m t at hl'
  change _ ≤ clippedLevelError ct rt M N n t at hr'
  linarith

end
end PoetFormal
