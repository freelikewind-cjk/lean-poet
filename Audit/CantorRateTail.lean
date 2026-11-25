import PoetFormal.CantorRateTail

open PoetFormal MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

#print axioms bernsteinChernoffParameter_pos
#print axioms bernsteinChernoffParameter_window
#print axioms bernsteinChernoff_exponent
#print axioms bounded_bernstein_upper_tail
#print axioms bounded_bernstein_abs_tail_real
#print axioms bounded_bernstein_abs_tail
#print axioms original_finite_tail_of_clipped
#print axioms stoppedCantor_clipped_tail
#print axioms stoppedCantor_original_tail
#print axioms cantorLogSize_one_le
#print axioms cantorLogTerminal_eight_le
#print axioms cantorLogTerminal_gap
#print axioms cantorLogTerminal_rpow_lower
#print axioms cantorLogTerminal_upper
#print axioms cantorDepthAtScale_log_bound
#print axioms scaledCantorStop_log_bound
#print axioms cantorLogSize_rpow_le
#print axioms cantorPieceDecayCoefficient_pos
#print axioms cantorChangeDecayCoefficient_pos
#print axioms cantorScaleDecay_polynomial_lower
#print axioms cantorChangeCommonDecay_eq
#print axioms exp_neg_mul_rpow_le_one
#print axioms cantorLogTerminal_piece_absorption
#print axioms cantorLogTerminal_change_absorption
#print axioms cantorAmplitudeTotalBound_log_rate
#print axioms cantorAmplitudeRateConstant_pos
#print axioms cantorLogTerminal_power_upper
#print axioms cantorLogTerminal_stopping_rate
#print axioms cantorScaleTotalBound_log_rate
#print axioms bernstein_exp_mono
#print axioms cantorAmplitudeTotalBound_sq_log_rate
#print axioms stoppedCantor_clipped_rate_tail
#print axioms stoppedCantor_original_rate_tail

namespace CantorRateTailExample
noncomputable section

theorem chernoff_values :
    bernsteinChernoffParameter 2 3 4 = 1 / 4 ∧
      bernsteinChernoffParameter 2 0 4 = 1 := by
  norm_num [bernsteinChernoffParameter]

theorem chernoff_exponent_value :
    -bernsteinChernoffParameter 2 3 4 * 4 +
      2 * bernsteinChernoffParameter 2 3 4 ^ 2 /
        (1 - bernsteinChernoffParameter 2 3 4 * 3) = -1 / 2 := by
  have h := bernsteinChernoff_exponent (V := 2) (C := 3) (x := 4)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem decay_constants :
    cantorPieceDecayCoefficient (1 / 2) 1 1 1 = 1 / 256 ∧
      cantorChangeDecayCoefficient (1 / 2) 1 1 = 1 / 4096 ∧
      cantorLogMultiplier (1 / 2) 1 1 1 1 = 6144 := by
  norm_num [cantorPieceDecayCoefficient, cantorChangeDecayCoefficient,
    cantorLogMultiplier, cantorGapScale]

theorem singleton_terminal : cantorLogTerminal (1 / 2) 1 6144 1 = 6216 := by
  norm_num [cantorLogTerminal, cantorTerminalBase, cantorLogSize, cantorGapScale]

theorem singleton_stop :
    scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      ({-7} : Finset ℤ) (by norm_num : 8 ≤ 6216) = 0 := by
  have h := scaledCantorStop_le_depth (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    ({-7} : Finset ℤ) (by norm_num : 8 ≤ 6216)
  have hd : cantorDepthAtScale ({-7} : Finset ℤ).card 6216 (by norm_num) = 0 :=
    (cantorDepthAtScale_zero_iff _ _ _).mpr (by norm_num)
  rw [hd] at h
  exact Nat.eq_zero_of_le_zero h

theorem rounding_bounds (A : ℕ) (hA : 1 ≤ A) :
    6144 * (1 + Real.log A) ≤ (cantorLogTerminal (1 / 2) 1 6144 A : ℝ) ∧
      (cantorLogTerminal (1 / 2) 1 6144 A : ℝ) ≤ 74 * (6144 * (1 + Real.log A)) := by
  constructor
  · simpa only [cantorLogSize, Real.rpow_one] using
      cantorLogTerminal_rpow_lower (r := 1) (L := 6144) (by norm_num) (by norm_num) (1 / 2) hA
  · have h := cantorLogTerminal_upper (r := 1) (L := 6144) (by norm_num) (by norm_num) (1 / 2) hA
    norm_num [cantorTerminalBase, cantorGapScale, cantorLogSize] at h
    exact h

theorem logarithm_absorption (A : ℕ) (hA : 1 ≤ A) :
    (1 + Real.log A) ^ (3 : ℝ) ≤ 64 * (A : ℝ) := by
  have h := cantorLogSize_rpow_le hA (b := 3) (p := 1) (by norm_num) (by norm_num)
  norm_num [cantorLogSize, Real.rpow_ofNat] at h ⊢
  exact h

theorem both_remainders_absorbed (A : ℕ) (hA : 1 ≤ A) :
    Real.exp (-cantorScaleDecay (1 / 2) 1 1 1 (cantorLogTerminal (1 / 2) 1 6144 A) / 2) *
        (A : ℝ) ^ (2 : ℝ) ≤ 1 ∧
      Real.exp (-cantorChangeCommonDecay (1 / 2) 1 1 (cantorLogTerminal (1 / 2) 1 6144 A)) *
        (A : ℝ) ^ (3 / 2 : ℝ) ≤ 1 := by
  constructor
  · have h := cantorLogTerminal_piece_absorption (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA
    norm_num only [decay_constants.2.2] at h
    norm_num at h ⊢
    exact h
  · have h := cantorLogTerminal_change_absorption (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
      (by norm_num) (by norm_num) (by norm_num) hA
    norm_num only [decay_constants.2.2] at h
    norm_num at h ⊢
    exact h

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
instance : IsProbabilityMeasure law := ⟨by
  norm_num [law]
  calc
    (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * (2 : ℝ≥0∞)⁻¹ := by rw [two_mul]
    _ = 1 := by norm_num [ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = 1 / 2 * f 0 + 1 / 2 * f 1 := by
  rw [law, integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num

def sample (ω : ℝ) : ℝ := if ω ≤ 0 then -1 else 1

theorem symmetric_actual_tail (x : ℝ) (hx : 0 < x) :
    law {ω | x ≤ |sample ω|} ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (4 + 2 * x))) := by
  have hX : Measurable sample := Measurable.ite
    (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
  have hM : ∀ᵐ ω ∂law, |sample ω| ≤ 1 := .of_forall (fun ω => by
    by_cases h : ω ≤ 0 <;> norm_num [sample, h])
  have hzero : (∫ ω, sample ω ∂law) = 0 := by norm_num [integral_law, sample]
  have hvar : (∫ ω, sample ω ^ 2 ∂law) = 1 := by norm_num [integral_law, sample]
  have hL (t : ℝ) (ht : |t| * 1 < 1) : blockLogLaplace law sample t ≤ 1 * t ^ 2 / (1 - |t| * 1) := by
    have h := bounded_block_logLaplace_le_variance law hX hM hzero ht.le
    rw [hvar, mul_one] at h
    apply h.trans
    apply (le_div_iff₀ (by linarith : 0 < 1 - |t| * 1)).mpr
    nlinarith only [mul_nonneg (sq_nonneg t) (abs_nonneg t)]
  have h := bounded_bernstein_abs_tail law hX hM (V := 1) (C := 1) (by norm_num) (by norm_num) hL hx
  simpa only [mul_one, one_mul] using h

theorem zero_scale_actual_tail (x : ℝ) (hx : 0 < x) :
    law {_ω | x ≤ |(0 : ℝ)|} ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / 4)) := by
  have hL (t : ℝ) (_ht : |t| * 0 < 1) :
      blockLogLaplace law (fun _ => (0 : ℝ)) t ≤ 1 * t ^ 2 / (1 - |t| * 0) := by
    simp [blockLogLaplace, blockLaplace, sq_nonneg]
  have h := bounded_bernstein_abs_tail law measurable_const
    (.of_forall (fun _ => show |(0 : ℝ)| ≤ 0 by norm_num))
    (V := 1) (C := 0) (by norm_num) (by norm_num) hL hx
  simpa using h

-- This tests the full original-sum endpoint for every positive finite set.
-- Source assumptions are explicit; this is not a constructed POET model.
theorem source_rate_all_sizes {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hz : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-x)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-(k : ℝ)))
    (s : Finset ℤ) (hsize : 1 ≤ s.card) {x : ℝ} (hx : 0 < x) :
    μ {ω | x + s.card * (2 * tailL4Budget 1 1 * Real.exp (-(1 + s.card / 16) / 2)) < |∑ z ∈ s, X z ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-x ^ 2 /
        (4 * cantorAmplitudeRateConstant (1 / 2) 1 1 1 1 ^ 2 * s.card +
          2 * cantorScaleRateConstant (1 / 2) 1 1 1 1 * s.card * x))) +
      s.card * ENNReal.ofReal (Real.exp (-(1 + s.card / 16))) := by
  have h := stoppedCantor_original_rate_tail μ hs hX hz (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa only [Real.rpow_one, neg_one_mul] using htail)
    (by simpa only [Real.rpow_one, neg_one_mul] using hmix) s hsize hx
  norm_num [cantorGapScale] at h
  simpa only [div_eq_mul_inv, one_mul, neg_add_rev, mul_comm (s.card : ℝ)] using h

#print axioms chernoff_values
#print axioms chernoff_exponent_value
#print axioms decay_constants
#print axioms singleton_terminal
#print axioms singleton_stop
#print axioms rounding_bounds
#print axioms logarithm_absorption
#print axioms both_remainders_absorbed
#print axioms integral_law
#print axioms symmetric_actual_tail
#print axioms zero_scale_actual_tail
#print axioms source_rate_all_sizes

end
end CantorRateTailExample
