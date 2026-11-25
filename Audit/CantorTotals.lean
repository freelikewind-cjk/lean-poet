import PoetFormal.QuantitativeCantorLaplace

open PoetFormal MeasureTheory
open scoped BigOperators

#print axioms cantor_scale_exponent_pos
#print axioms cantorRootEnvelope_polynomial
#print axioms cantorScaleParameter_inv_le
#print axioms cantorChangeScale_polynomial
#print axioms cantorTerminalScale_polynomial
#print axioms scaledCantorStop_prefix_power_sum
#print axioms scaledCantorStop_shifted_power_sum
#print axioms stoppedCantorScale_sum_le
#print axioms sqrt_exp_half
#print axioms sqrt_quadratic_exp
#print axioms sqrt_clip_variance_le
#print axioms sqrt_cantorPieceVariance_le
#print axioms sqrt_cantorChangeVariance_le
#print axioms stoppedCantorAmplitude_total_le
#print axioms cantorAmplitudeTotalBound_pos
#print axioms stoppedCantor_quantitative_logLaplace

namespace CantorTotalsExample
noncomputable section

theorem harmonic_exponent : (0 : ℝ) < 1 + 1 / 1 - 1 :=
  cantor_scale_exponent_pos (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem chosen_depth : cantorDepthAtScale 256 64 (by norm_num) = 2 := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · norm_num
  · intro n hn
    interval_cases n <;> norm_num

theorem scale_coefficients :
    cantorRootScaleCoefficient (1 / 2) 1 1 1 1 = 64 ∧
    cantorChangeScaleCoefficient (1 / 2) 1 1 1 = 1280 ∧
    cantorTerminalScaleCoefficient (1 / 2) 1 1 = 9 / 4 := by
  norm_num [cantorRootScaleCoefficient, cantorWindowConstant, cantorWindowCoefficient,
    cantorChangeScaleCoefficient, cantorTerminalScaleCoefficient, cantorGapScale]

theorem piece_inverse_bound : (cantorScaleParameter (1 / 2) 1 1 1 1 256 64)⁻¹ ≤ 18432 := by
  have h := cantorScaleParameter_inv_le (q := 1 / 2) (c := 1) (ct := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1
    (A := 256) (B := 64) (by norm_num) (by norm_num)
  norm_num [scale_coefficients.1, cantorLeafWindowConstant, cantorGapScale, Real.rpow_ofNat] at h
  exact h

theorem change_polynomial_bound : cantorChangeScale (1 / 2) 1 1 1 36 ≤ 46080 := by
  have h := cantorChangeScale_polynomial (q := 1 / 2) (r := 1) (ct := 1) (rt := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n := 36) (by norm_num)
  norm_num [scale_coefficients.2.1] at h
  exact h

theorem terminal_polynomial_bound : cantorTerminalScale (1 / 2) 1 1 64 ≤ 9216 := by
  have h := cantorTerminalScale_polynomial (q := 1 / 2) (r := 1) (rt := 1)
    (by norm_num) (by norm_num) (by norm_num) (B := 64) (by norm_num)
  norm_num [scale_coefficients.2.2, Real.rpow_ofNat] at h
  exact h

theorem one_stage_total : cantorScaleTotalBound (1 / 2) 1 1 1 1 256 64 1 = 699392 := by
  norm_num [cantorScaleTotalBound, scale_coefficients.1, scale_coefficients.2.1,
    scale_coefficients.2.2, cantorLeafWindowConstant, cantorGapScale, Real.rpow_ofNat]

theorem actual_total_cap (s : Finset ℤ) (hs : s.card = 256) :
    cantorScaleTotalBound (1 / 2) 1 1 1 1 256 64
      (scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s (by norm_num : 8 ≤ 64)) ≤ 701440 := by
  have hk := scaledCantorStop_le_depth (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s (by norm_num : 8 ≤ 64)
  rw [hs, chosen_depth] at hk
  have hkr : (scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s (by norm_num : 8 ≤ 64) : ℝ) ≤ 2 := by
    exact_mod_cast hk
  norm_num [cantorScaleTotalBound, scale_coefficients.1, scale_coefficients.2.1,
    scale_coefficients.2.2, cantorLeafWindowConstant, cantorGapScale, Real.rpow_ofNat]
  linarith only [hkr]

theorem both_signs : |(1 / 1000000 : ℝ)| * 701440 < 1 ∧ |(-1 / 1000000 : ℝ)| * 701440 < 1 := by
  norm_num

theorem initial_clip (s : Finset ℤ) (hs : s.card = 256) :
    stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s (by norm_num : 8 ≤ 64) 1 1 0 = 21 := by
  norm_num [stoppedCantorClipLevel, scaledCantorDepths, scaledCantorRemainder, hs,
    chosen_depth, geometricCantorClipLevel, cantorGapTarget, cantorGapScale]

theorem square_root_exponential : Real.sqrt (Real.exp (-4)) = Real.exp (-2) := by
  rw [sqrt_exp_half]
  norm_num

theorem change_decay : cantorChangeCommonDecay (1 / 2) 1 1 64 = 1 / 64 := by
  norm_num [cantorChangeCommonDecay, cantorGapScale]

theorem empty_block_scale : cantorScaleTotalBound (1 / 2) 1 1 1 1 0 64 0 = 9216 := by
  norm_num [cantorScaleTotalBound, scale_coefficients.1, scale_coefficients.2.1,
    scale_coefficients.2.2, cantorLeafWindowConstant, cantorGapScale, Real.rpow_ofNat]

theorem quantitative_source_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-x)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-(k : ℝ)))
    (s : Finset ℤ) (hcard : s.card = 256) {t : ℝ} (ht : |t| ≤ 1 / 1000000) :
    blockLogLaplace μ (clippedFiniteSum μ X 21 s) t ≤
      (cantorAmplitudeTotalBound (1 / 2) 1 1 1 1 256 64) ^ 2 * t ^ 2 /
        (1 - |t| * cantorScaleTotalBound (1 / 2) 1 1 1 1 256 64
          (scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s (by norm_num : 8 ≤ 64))) := by
  have hcap := actual_total_cap s hcard
  have hm := mul_le_mul_of_nonneg_left hcap (abs_nonneg t)
  have hwindow : |t| * cantorScaleTotalBound (1 / 2) 1 1 1 1 s.card 64
      (scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s (by norm_num : 8 ≤ 64)) < 1 := by
    rw [hcard]
    nlinarith only [hm, ht]
  have h := stoppedCantor_quantitative_logLaplace μ hs hX (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa only [Real.rpow_one, neg_one_mul] using htail)
    (by simpa only [Real.rpow_one, neg_one_mul] using hmix) s (by norm_num : 8 ≤ 64)
    (by norm_num [cantorGapScale]) hwindow
  simpa only [initial_clip s hcard, hcard] using h

#print axioms harmonic_exponent
#print axioms chosen_depth
#print axioms scale_coefficients
#print axioms piece_inverse_bound
#print axioms change_polynomial_bound
#print axioms terminal_polynomial_bound
#print axioms one_stage_total
#print axioms actual_total_cap
#print axioms both_signs
#print axioms initial_clip
#print axioms square_root_exponential
#print axioms change_decay
#print axioms empty_block_scale
#print axioms quantitative_source_bound

end
end CantorTotalsExample
