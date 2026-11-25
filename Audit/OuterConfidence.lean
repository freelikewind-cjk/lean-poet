import PoetFormal.PoetGrowthConcentration

open PoetFormal MeasureTheory Filter Asymptotics
open scoped Topology

#print axioms outerClipCoefficient_pos
#print axioms outerSource_scale_constant_nonneg
#print axioms outerSourceClipLevel_power_upper
#print axioms outerSourceClipLevel_decay_lower
#print axioms outer_block_count_bounds
#print axioms outerSource_envelope_tail
#print axioms outerBlockMultiplier_one_le
#print axioms outerBlockMultiplier_mixing
#print axioms outerBlockMultiplier_clipping
#print axioms outerLogBlock_pos
#print axioms outerLogBlock_power_lower
#print axioms outerLogBlock_upper
#print axioms outerLogBlock_budgets
#print axioms outer_mixing_loss_absorbed
#print axioms outer_clipping_losses_absorbed
#print axioms outerGaussianRadius_one_le
#print axioms outerGaussianRadius_sq
#print axioms outer_scale_radius_le
#print axioms outer_gaussian_exponent_le
#print axioms outer_remainder_bias_le
#print axioms outer_polynomial_loss_le
#print axioms outer_sample_gate
#print axioms outerSource_confidence_at_block
#print axioms outerSource_confidence_tail
#print axioms outerLogBlock_power_upper
#print axioms outerLogBlock_gate_eventually
#print axioms poetProductTailExponent_pos
#print axioms poetDimensionExponent_pos
#print axioms poet_product_scale_positive
#print axioms poet_original_growth_margin
#print axioms poet_product_geometric_condition
#print axioms poet_original_growth_block_gate
#print axioms poet_scalar_confidence_eventually

namespace OuterConfidenceExample
noncomputable section

theorem source_constants :
    outerClipCoefficient (1 / 2) 1 1 = 9 / 8 ∧
      outerBlockMultiplier 1 (1 * cantorGapScale (1 / 2) ^ (1 : ℝ)) = 32 := by
  norm_num [outerClipCoefficient, outerBlockMultiplier, cantorGapScale]

theorem rounded_lengths : outerLogBlock 1 32 5 = 160 ∧ outerLogBlock 1 1 (5 / 3) = 2 := by
  have hf : ⌈(5 / 3 : ℝ)⌉₊ = 2 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  norm_num [outerLogBlock, hf]

theorem undersized_sample_excluded : ¬ 2 * (1 : ℝ) ^ (2 : ℝ) ≤ Real.sqrt (3 : ℕ) := by
  norm_num only [Real.one_rpow, mul_one, Nat.cast_ofNat]
  intro hh
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith

theorem actual_gaussian_window :
    outerGaussianRadius 65536 4 = 512 ∧
    Real.exp (-outerGaussianRadius 65536 4 ^ 2 /
      (8 * 2 * (65536 : ℕ) + 4 * 3 * (4 : ℝ) ^ (2 - 1 : ℝ) * outerGaussianRadius 65536 4)) ≤
      Real.exp (-(1 / 7)) := by
  have h256 : Real.sqrt 65536 = 256 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor
  · norm_num [outerGaussianRadius, h256, h2]
  · have h := outer_gaussian_exponent_le (A := 4) (N := 65536) (r := 1) (m := 2) (y := 4)
      (V := 2) (C := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [h256])
    norm_num at h ⊢
    exact h

theorem rounded_large_sample_gate :
    2 * (outerSourceBlockLength (1 / 2) 1 1 1 (2 ^ 64) 1 : ℝ) ^ (1 + 1 / 1 : ℝ) ≤
      Real.sqrt (2 ^ 64 : ℕ) := by
  have hn : (1 : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ) := by norm_num
  have hl0 := Real.log_nonneg hn
  have hl : Real.log (((2 ^ 64 : ℕ) : ℝ)) ≤ 64 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    change (64 : ℝ) * Real.log 2 ≤ 64
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hu := outerLogBlock_upper (r := 1) (L := 32) (H := 1 + Real.log ((2 ^ 64 : ℕ) : ℝ))
    (by norm_num) (by norm_num) (by linarith)
  have hA : (outerSourceBlockLength (1 / 2) 1 1 1 (2 ^ 64) 1 : ℝ) ≤ 4160 := by
    dsimp only [outerSourceBlockLength]
    rw [source_constants.2]
    norm_num only [one_div_one, Real.rpow_one] at hu
    have hcast : (((2 ^ 64 : ℕ) : ℝ)) = 18446744073709551616 := by norm_num
    rw [hcast] at hl ⊢
    linarith only [hu, hl]
  have hs : Real.sqrt (((2 ^ 64 : ℕ) : ℝ)) = 4294967296 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    norm_num
  rw [hs]
  norm_num only [div_self (by norm_num : (1 : ℝ) ≠ 0), one_add_one_eq_two, Real.rpow_two]
  have hA0 : 0 ≤ (outerSourceBlockLength (1 / 2) 1 1 1 (2 ^ 64) 1 : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem exponent_values :
    poetDimensionExponent 1 1 1 = 2 / 13 ∧ poetProductTailExponent 1 1 = 1 / 9 ∧
    2 * (1 + 1 / poetProductTailExponent 1 1) * (poetDimensionExponent 1 1 1 / 6) = 20 / 39 ∧
    poetDimensionExponent 2 4 3 = 24 / 77 ∧ poetProductTailExponent 2 4 = 1 / 4 := by
  norm_num [poetDimensionExponent, poetProductTailExponent]

theorem arbitrary_source_exponents {ru rf rm : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    0 < 1 + rm / poetProductTailExponent ru rf - rm ∧
    ((1 / 2 : ℝ) / 2) ^ (rm / poetProductTailExponent ru rf - rm) ≤ 2 ∧
    2 * (1 + rm / poetProductTailExponent ru rf) * (poetDimensionExponent ru rf rm / 6) < rm :=
  ⟨poet_product_scale_positive hu hf hm, poet_product_geometric_condition hu hf hm,
    poet_original_growth_margin hu hf hm⟩

theorem logarithmic_sequence_gate :
    ∀ᶠ n : ℕ in atTop,
      2 * (outerSourceBlockLength (1 / 2) 1 1 1 n (Real.log n) : ℝ) ^ (10 : ℝ) ≤ Real.sqrt n := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hy : (fun n : ℕ => Real.log n) =o[atTop] (fun n => (n : ℝ) ^ (poetDimensionExponent 1 1 1 / 6)) := by
    exact (isLittleO_log_rpow_atTop (show 0 < poetDimensionExponent 1 1 1 / 6 by
      norm_num [poetDimensionExponent])).comp_tendsto hN
  have hy1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hN).eventually (eventually_ge_atTop 1)
  have h := poet_original_growth_block_gate (N := fun n => n) (y := fun n => Real.log n)
    (ru := 1) (rf := 1) (rm := 1) (c := 1) (ct := 1)
    (by norm_num) (by norm_num) (by norm_num) tendsto_id hy hy1
  have he : 1 + 1 / poetProductTailExponent 1 1 = (10 : ℝ) := by norm_num [poetProductTailExponent]
  simpa only [he] using h

-- The actual original-source endpoint is applied with the rounded gate above.
-- This conditional regression is not a full nondegenerate POET model witness.
theorem source_large_sample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hz : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-x)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-(k : ℝ))) :
    μ {ω | (13 / 2 + 2 * tailL4Budget 1 1) * outerGaussianRadius (2 ^ 64) 1 <
      |∑ k ∈ Finset.range (2 ^ 64), X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-1 /
        (8 * cantorAmplitudeRateConstant (1 / 2) 1 1 1 1 ^ 2 + 4 * cantorScaleRateConstant (1 / 2) 1 1 1 1)) +
        45 * Real.exp (-1)) := by
  have h := outerSource_confidence_tail μ hs hX hz (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa only [Real.rpow_one, neg_one_mul] using htail)
    (by simpa only [Real.rpow_one, neg_one_mul] using hmix) (by norm_num : 1 ≤ 2 ^ 64)
    (by norm_num : (1 : ℝ) ≤ 1) rounded_large_sample_gate
  norm_num only [source_constants.1] at h
  exact h

#print axioms source_constants
#print axioms rounded_lengths
#print axioms undersized_sample_excluded
#print axioms actual_gaussian_window
#print axioms rounded_large_sample_gate
#print axioms exponent_values
#print axioms arbitrary_source_exponents
#print axioms logarithmic_sequence_gate
#print axioms source_large_sample

end
end OuterConfidenceExample
