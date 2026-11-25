import PoetFormal.OuterBlockAssembly

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal

#print axioms alpha_event_discrepancy
#print axioms finitePartitionWeight_sum
#print axioms finitePartitionLaplace_nonneg
#print axioms finitePartition_tail_split
#print axioms finitePartition_chernoff_step
#print axioms finitePartition_zero_tail
#print axioms integral_finitePartition
#print axioms finitePartitionLaplace_eq
#print axioms finitePartition_sum_tail
#print axioms boundedQuantizationIndex_fiber
#print axioms boundedQuantizationIndex_measurable
#print axioms quantizeDown_measurable
#print axioms quantizeDown_error
#print axioms quantizeDown_abs_le
#print axioms boundedQuantizationBins_upper
#print axioms quantizeDown_sum_error
#print axioms quantizeDown_laplace_le
#print axioms quantized_blocks_upper_tail
#print axioms bounded_blocks_product_laplace_le
#print axioms quantized_blocks_bernstein_upper_tail
#print axioms quantized_blocks_bernstein_abs_tail
#print axioms Mixing.IsStrictlyStationary.alphaMixCoeff_shift
#print axioms separatedBlockIndex_past
#print axioms separatedBlockIndex_future
#print axioms separatedBlock_logLaplace
#print axioms separated_blocks_tail_with_grid
#print axioms separated_blocks_bernstein_tail
#print axioms paired_blocks_sum
#print axioms separatedBlock_as_range
#print axioms process_paired_blocks_sum
#print axioms bounded_remainder_sum
#print axioms outer_blocks_bernstein_tail
#print axioms outer_blocks_tail_for_sample

namespace OuterBlockExample
noncomputable section

theorem negative_rounding : quantizeDown 2 (1 / 2) (-1 / 4) = -1 / 2 := by
  have hf : ⌊(7 / 2 : ℝ)⌋₊ = 3 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  norm_num [quantizeDown, boundedQuantizationValue, boundedQuantizationIndex]
  norm_num [hf]

theorem endpoint_rounding :
    quantizeDown 2 (1 / 2) (-2) = -2 ∧ quantizeDown 2 (1 / 2) 2 = 2 := by
  norm_num [quantizeDown, boundedQuantizationValue, boundedQuantizationIndex]

theorem nonintegral_grid :
    boundedQuantizationBins 1 (3 / 5) = 5 ∧ quantizeDown 1 (3 / 5) 1 = 4 / 5 ∧
      quantizeDown 1 (3 / 5) 100 = 7 / 5 := by
  have hf : ⌊(10 / 3 : ℝ)⌋₊ = 3 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hc : ⌈(10 / 3 : ℝ)⌉₊ = 4 := (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
  have hg : ⌊(505 / 3 : ℝ)⌋₊ = 168 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  norm_num [boundedQuantizationBins, quantizeDown, boundedQuantizationValue, boundedQuantizationIndex]
  norm_num [hf, hc, hg]

theorem zero_range_grid : boundedQuantizationBins 0 (1 / 2) = 1 ∧ quantizeDown 0 (1 / 2) 0 = 0 := by
  norm_num [boundedQuantizationBins, quantizeDown, boundedQuantizationValue, boundedQuantizationIndex]

theorem negative_offset_times :
    separatedBlockIndex 3 (-7) 0 0 = -7 ∧ separatedBlockIndex 3 (-7) 0 2 = -5 ∧
      separatedBlockCut 3 (-7) 1 = -4 ∧ separatedBlockIndex 3 (-7) 1 0 = -1 := by
  norm_num [separatedBlockIndex, separatedBlockCut]

theorem actual_parity_coverage :
    (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range 3, ((2 * j * 3 + k : ℕ) : ℝ) ^ 2) = 154 ∧
      (∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range 3, ((2 * j * 3 + 3 + k : ℕ) : ℝ) ^ 2) = 352 ∧
      (∑ k ∈ Finset.range 12, (k : ℝ) ^ 2) = 506 := by
  have h := paired_blocks_sum (fun k => (k : ℝ) ^ 2) 3 2
  norm_num [Finset.sum_range_succ] at h ⊢

theorem terminal_remainder_kept :
    14 / (2 * 3) = (2 : ℕ) ∧ 14 % (2 * 3) = (2 : ℕ) ∧
      (∑ k ∈ Finset.range 2, ((12 + k : ℕ) : ℝ) ^ 2) = 313 ∧
      (∑ k ∈ Finset.range 14, (k : ℝ) ^ 2) = 819 := by
  norm_num [Finset.sum_range_succ]

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

def label (ω : ℝ) : Bool := if ω ≤ 0 then false else true
def value (j : Bool) : ℝ := if j then 1 else -1
def coin (ω : ℝ) : ℝ := value (label ω)

theorem label_measurable : Measurable label :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem coin_measurable : Measurable coin :=
  (measurable_of_countable value).comp label_measurable

theorem dependence_changes_tail :
    law.real {ω | 2 ≤ coin ω + coin ω} = 1 / 2 ∧
      (∑ j : Bool, law.real {ω | 2 - value j ≤ coin ω} * finitePartitionWeight law label j) = 1 / 4 := by
  norm_num [law, measureReal_def, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply,
    Set.indicator_apply, finitePartitionWeight, coin, label, value]

theorem alpha_same_law : Mixing.alphaMixCoeff law (inferInstance : MeasurableSpace ℝ) inferInstance ≤ 1 / 4 := by
  have htwo : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul]
    norm_num [ENNReal.mul_inv_cancel]
  unfold Mixing.alphaMixCoeff
  apply Real.sSup_le _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rintro z ⟨A, B, _, _, rfl⟩
  by_cases hA0 : (0 : ℝ) ∈ A <;> by_cases hA1 : (1 : ℝ) ∈ A <;>
    by_cases hB0 : (0 : ℝ) ∈ B <;> by_cases hB1 : (1 : ℝ) ∈ B <;>
    norm_num [law, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply,
      Set.indicator_apply, hA0, hA1, hB0, hB1, htwo]

theorem paid_partition_comparison :
    law.real {ω | 2 ≤ coin ω + value (label ω)} ≤ 1 / 4 + 2 * (1 / 4 : ℝ) := by
  have h := finitePartition_tail_split coin_measurable
    (fun j => measurableSet_eq_fun label_measurable measurable_const) value 2 alpha_same_law
  have he : (∑ j : Bool, law.real {ω | 2 - value j ≤ coin ω} * finitePartitionWeight law label j) = 1 / 4 :=
    dependence_changes_tail.2
  simpa only [he, Fintype.card_bool, Nat.cast_ofNat] using h

theorem finite_laplace_matches_integral : finitePartitionLaplace law label value (Real.log 2) = 5 / 4 := by
  rw [finitePartitionLaplace_eq (fun j => measurableSet_eq_fun label_measurable measurable_const)]
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hn : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h2]; norm_num
  norm_num [blockLaplace, integral_law, label, value, h2, hn]

theorem coin_block_laplace {t : ℝ} (ht : |t| < 1) :
    blockLogLaplace law coin t ≤ t ^ 2 / (1 - |t|) := by
  have hb : ∀ᵐ ω ∂law, |coin ω| ≤ 1 := .of_forall (fun ω => by
    by_cases h : ω ≤ 0 <;> norm_num [coin, label, value, h])
  have hz : (∫ ω, coin ω ∂law) = 0 := by norm_num [integral_law, coin, label, value]
  have h := bounded_block_logLaplace_le_variance law coin_measurable hb hz (by simpa using ht.le)
  norm_num [integral_law, coin, label, value] at h
  apply h.trans
  apply (le_div_iff₀ (by linarith : 0 < 1 - |t|)).mpr
  nlinarith only [mul_nonneg (sq_nonneg t) (abs_nonneg t)]

-- This constant-in-time process is deliberately not mixing at infinity.
-- c=0 is only a bounded-coefficient regression test, not the POET model.
theorem actual_outer_dependent_process (x : ℝ) (hx : 0 < x) :
    law.real {ω | 2 * x + 1 ≤ |∑ k ∈ Finset.range 5, (fun _ : ℤ => coin) k ω|} ≤
      4 * Real.exp (-x ^ 2 / (32 + 4 * x)) + (64 / x + 16) := by
  let X : ℤ → ℝ → ℝ := fun _ => coin
  have hs : Mixing.IsStrictlyStationary X law := by intro n idx k; rfl
  have hb : ∀ z ω, |X z ω| ≤ 1 := fun _ ω => by
    by_cases h : ω ≤ 0 <;> norm_num [X, coin, label, value, h]
  have hz : ∀ z, (∫ ω, X z ω ∂law) = 0 := fun _ => by norm_num [X, integral_law, coin, label, value]
  have hm (k : ℕ) (_hk : 0 < k) : Mixing.alphaMixCoeff law (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-(0 : ℝ) * (k : ℝ) ^ (1 : ℝ)) := by
    simpa using (Mixing.alphaMixCoeff_le_one (μ := law) (m₁ := Mixing.pastSigma X 0) (m₂ := Mixing.futureSigma X k))
  have hl (t : ℝ) (ht : |t| * 1 < 1) :
      blockLogLaplace law (processBlock X (fun k : Fin 1 => (k : ℤ))) t ≤ 1 * t ^ 2 / (1 - |t| * 1) := by
    have he : processBlock X (fun k : Fin 1 => (k : ℤ)) = coin := by funext ω; simp [processBlock, X]
    rw [he]
    simpa using coin_block_laplace (by simpa using ht)
  have h := outer_blocks_tail_for_sample hs (fun _ => coin_measurable) (by norm_num : (0 : ℝ) ≤ 1) hb hz hm
    (A := 1) (N := 5) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) hx hl
  norm_num at h
  exact h

#print axioms negative_rounding
#print axioms endpoint_rounding
#print axioms nonintegral_grid
#print axioms zero_range_grid
#print axioms negative_offset_times
#print axioms actual_parity_coverage
#print axioms terminal_remainder_kept
#print axioms integral_law
#print axioms dependence_changes_tail
#print axioms alpha_same_law
#print axioms paid_partition_comparison
#print axioms finite_laplace_matches_integral
#print axioms coin_block_laplace
#print axioms actual_outer_dependent_process

end
end OuterBlockExample
