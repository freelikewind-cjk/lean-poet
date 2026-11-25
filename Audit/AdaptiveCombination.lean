import PoetFormal.AdaptiveCantorCombination

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal

#print axioms bounded_sum_abs
#print axioms bounded_sum_integral_zero
#print axioms weighted_block_logLaplace_le
#print axioms weighted_block_logLaplace_bound
#print axioms bernstein_amplitude_sum_pos
#print axioms bernsteinCombinationWeight_pos
#print axioms bernsteinCombinationWeight_sum
#print axioms bernsteinCombinationWeight_scaled_window
#print axioms bernsteinCombinationWeight_term
#print axioms dependent_bernstein_combination
#print axioms clippedFiniteSum_asBlock
#print axioms clippedFiniteSum_measurable
#print axioms clippedFiniteSum_abs_le
#print axioms clippedFiniteSum_integrable
#print axioms clippedFiniteSum_integral_zero
#print axioms clippedFiniteChange_measurable
#print axioms clippedFiniteChange_abs_le
#print axioms clippedFiniteChange_integral_zero
#print axioms clippedFiniteChange_L1
#print axioms clippedFiniteChange_logLaplace
#print axioms clippedFiniteChange_logLaplace_absorbed
#print axioms adaptiveCantor_sum
#print axioms adaptiveCantorComponent_sum
#print axioms adaptiveCantorComponent_measurable
#print axioms adaptiveCantorComponent_abs_le
#print axioms adaptiveCantorComponent_integral_zero
#print axioms adaptiveCantor_weighted_logLaplace
#print axioms dependent_quadratic_window_combination
#print axioms adaptiveCantor_bernstein_combination

namespace AdaptiveCombinationExample
noncomputable section

def law : Measure ℝ := (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
instance : IsProbabilityMeasure law := ⟨by
  norm_num [law]
  calc
    (3 / 4 : ℝ≥0∞) + 4⁻¹ = (3 + 1) * 4⁻¹ := by rw [add_mul, div_eq_mul_inv, one_mul]
    _ = 1 := by norm_num [ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = 3 / 4 * f 0 + 1 / 4 * f 1 := by
  rw [law, integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
    ((integrable_dirac (by finiteness)).smul_measure (by finiteness))]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num

def sample (ω : ℝ) : ℝ := if ω ≤ 0 then -1 else 3
theorem sample_measurable : Measurable sample :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

def C : ℝ → ℝ := centeredClip law 1 sample
def pair : Fin 2 → ℝ → ℝ := ![C, fun ω => 2 * C ω]
def amplitudes : Fin 2 → ℝ := ![1, 2]
def scales : Fin 2 → ℝ := ![2, 4]

theorem pair_measurable (i : Fin 2) : Measurable (pair i) := by
  fin_cases i
  · exact centeredClip_measurable law sample_measurable 1
  · exact (centeredClip_measurable law sample_measurable 1).const_mul 2

theorem pair_bounds (i : Fin 2) : ∀ᵐ ω ∂law, |pair i ω| ≤ scales i := by
  apply Filter.Eventually.of_forall
  intro ω
  have h : |C ω| ≤ 2 := by
    simpa only [C, mul_one] using centeredClip_abs_le law (X := sample) (by norm_num : (0 : ℝ) ≤ 1) ω
  fin_cases i
  · simpa [pair, scales] using h
  · change |2 * C ω| ≤ 4
    rw [abs_mul]
    norm_num
    linarith

theorem pair_centered (i : Fin 2) : (∫ ω, pair i ω ∂law) = 0 := by
  fin_cases i <;> norm_num [pair, C, centeredClip, integral_law, sample, realClip]

theorem pair_variances (i : Fin 2) : (∫ ω, pair i ω ^ 2 ∂law) ≤ amplitudes i ^ 2 := by
  fin_cases i <;> norm_num [pair, C, amplitudes, centeredClip, integral_law, sample, realClip]

theorem shared_randomness : (∫ ω, pair 0 ω * pair 1 ω ∂law) = 3 / 2 := by
  norm_num [pair, C, centeredClip, integral_law, sample, realClip]

theorem dependent_pair_bound :
    blockLogLaplace law (fun ω => 3 * C ω) (1 / 8) ≤ 9 / 16 := by
  have hB (i : Fin 2) (u : ℝ) (hu : |u| * scales i < 1) :
      blockLogLaplace law (pair i) u ≤ amplitudes i ^ 2 * u ^ 2 := by
    have h := bounded_block_logLaplace_le_variance law (pair_measurable i) (pair_bounds i)
      (pair_centered i) hu.le
    have hv := mul_le_mul_of_nonneg_left (pair_variances i) (sq_nonneg u)
    exact h.trans (by nlinarith only [hv])
  have h := dependent_quadratic_window_combination law pair_measurable pair_bounds pair_centered
    (σ := amplitudes) (c := scales) (t := 1 / 8)
    (by intro i; fin_cases i <;> norm_num [amplitudes])
    (by intro i; fin_cases i <;> norm_num [scales]) hB
    (by norm_num [scales, Fin.sum_univ_succ])
  have he : (fun ω => ∑ i, pair i ω) = (fun ω => 3 * C ω) := by
    funext ω
    simp only [pair, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    ring
  rw [he] at h
  norm_num [amplitudes, scales, Fin.sum_univ_succ] at h
  exact h

theorem unequal_time_weights :
    bernsteinCombinationWeight (![1, 2] : Fin 2 → ℝ) ![1, 3] (1 / 8) = ![7 / 24, 17 / 24] := by
  funext i
  fin_cases i <;> norm_num [bernsteinCombinationWeight, Fin.sum_univ_succ]

theorem negative_time_weights :
    bernsteinCombinationWeight (![1, 2] : Fin 2 → ℝ) ![1, 3] (-1 / 8) = ![7 / 24, 17 / 24] := by
  funext i
  fin_cases i <;> norm_num [bernsteinCombinationWeight, Fin.sum_univ_succ]

def times : Finset ℤ := (Finset.range 16).image (fun n : ℕ => (n : ℤ))
def levels (j : ℕ) : ℝ := if j = 0 then 3 else 1
def X : ℤ → ℝ → ℝ := fun _ => sample

theorem times_card : times.card = 16 := by
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro a b hab
    change (a : ℤ) = (b : ℤ) at hab
    exact_mod_cast hab
  rw [times, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem piece_card : (cantorPiece times (1 / 2) (fun _ => 1) 0).card = 14 := by
  have hf : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [cantorPiece, cantorRemainder, finiteCantorSubset_card, times_card]
  norm_num [cantorLeafSize, cantorGapMass, Finset.sum_range_succ,
    geometricCantorGap, cantorGapTarget, cantorGapScale, cantorCount, hf]

theorem remainder_card : (cantorRemainder times (1 / 2) (fun _ => 1) 1).card = 2 := by
  have h := Finset.card_sdiff_add_card_eq_card
    (cantorPiece_subset_remainder (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times (fun _ => 1) 0)
  change (cantorRemainder times (1 / 2) (fun _ => 1) 1).card +
    (cantorPiece times (1 / 2) (fun _ => 1) 0).card = times.card at h
  rw [piece_card, times_card] at h
  omega

theorem finite_constant_sum (s : Finset ℤ) (M ω : ℝ) :
    clippedFiniteSum law X M s ω = s.card * centeredClip law M sample ω := by
  simp [clippedFiniteSum, centeredClippedProcess, X]

theorem actual_correction_values :
    adaptiveCantorChange law X times (1 / 2) (fun _ => 1) levels 0 0 = -1 ∧
    adaptiveCantorChange law X times (1 / 2) (fun _ => 1) levels 0 1 = 3 := by
  norm_num [adaptiveCantorChange, clippedFiniteChange, finite_constant_sum, remainder_card,
    levels, centeredClip, integral_law, sample, realClip]

theorem correction_cannot_be_dropped :
    clippedFiniteSum law X (levels 0) times 0 = -16 ∧
    adaptiveCantorPiece law X times (1 / 2) (fun _ => 1) levels 0 0 +
      adaptiveCantorTerminal law X times (1 / 2) (fun _ => 1) levels 1 0 = -15 := by
  norm_num [adaptiveCantorPiece, adaptiveCantorTerminal, finite_constant_sum, piece_card,
    remainder_card, times_card, levels, centeredClip, integral_law, sample, realClip]

theorem actual_decomposition (ω : ℝ) :
    clippedFiniteSum law X 3 times ω =
      adaptiveCantorPiece law X times (1 / 2) (fun _ => 1) levels 0 ω +
      adaptiveCantorChange law X times (1 / 2) (fun _ => 1) levels 0 ω +
      adaptiveCantorTerminal law X times (1 / 2) (fun _ => 1) levels 1 ω := by
  have h := adaptiveCantor_sum law (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    X times (fun _ => 1) levels 1 ω
  simpa only [Finset.sum_range_one, levels, ite_true] using h

theorem change_is_centered :
    (∫ ω, adaptiveCantorChange law X times (1 / 2) (fun _ => 1) levels 0 ω ∂law) = 0 := by
  rw [integral_law, actual_correction_values.1, actual_correction_values.2]
  norm_num

theorem equal_levels_change (s : Finset ℤ) (M ω : ℝ) :
    clippedFiniteChange law X M M s ω = 0 := by
  simp only [clippedFiniteChange, sub_self]

theorem zero_stage_decomposition :
    (fun ω => ∑ i : AdaptiveCantorIndex 0,
      adaptiveCantorComponent law X times (1 / 2) (fun _ => 1) levels 0 i ω) =
      clippedFiniteSum law X (levels 0) times :=
  adaptiveCantorComponent_sum law (by norm_num) (by norm_num) X times (fun _ => 1) levels 0

#print axioms shared_randomness
#print axioms dependent_pair_bound
#print axioms unequal_time_weights
#print axioms negative_time_weights
#print axioms times_card
#print axioms piece_card
#print axioms remainder_card
#print axioms finite_constant_sum
#print axioms actual_correction_values
#print axioms correction_cannot_be_dropped
#print axioms actual_decomposition
#print axioms change_is_centered
#print axioms equal_levels_change
#print axioms zero_stage_decomposition

end
end AdaptiveCombinationExample
