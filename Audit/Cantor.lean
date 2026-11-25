import PoetFormal.CantorSubsequence

open PoetFormal
open scoped BigOperators

#print axioms cantorCount_eq
#print axioms cantorGapMass_succ
#print axioms cantorSpan_eq
#print axioms cantorIndex_lt_span
#print axioms cantorIndex_injective
#print axioms cantorSet_card
#print axioms cantorSet_subset_span
#print axioms cantor_sum_split
#print axioms cantor_budget_identity
#print axioms cantor_retained_at_least_half
#print axioms cantor_span_le_sample
#print axioms cantorGapScale_pos
#print axioms cantorGapTarget_nonneg
#print axioms geometricCantorGap_le
#print axioms cantorGapTarget_weighted_sum_le
#print axioms geometricCantorGap_mass_le
#print axioms geometricCantorGap_budget
#print axioms geometricCantor_retained_half
#print axioms cantorGapTarget_baseline_le
#print axioms geometricCantorGap_lower
#print axioms cantorGapTarget_antitone
#print axioms geometricCantorGap_antitone
#print axioms geometricCantor_span_le
#print axioms geometricCantor_set_spec
#print axioms cantorTimes_injective
#print axioms cantorTimes_lt_end
#print axioms cantorTimes_ge_start
#print axioms cantor_processBlock_split
#print axioms cantorAccumulatedError_eq_sum
#print axioms cantor_block_logLaplace_le
#print axioms cantorGeometricRatio_mem
#print axioms cantorGeometricRatio_power
#print axioms geometricCantorClipLevel_pos
#print axioms geometricCantorClipLevel_antitone
#print axioms geometricCantorClipLevel_tail_power
#print axioms geometricCantor_logLaplace_bound
#print axioms strictMono_int_gap
#print axioms mapped_cantor_processBlock_split
#print axioms mapped_cantor_block_logLaplace_le

namespace CantorExample
noncomputable section

def gaps : ℕ → ℕ := fun j => if j = 0 then 3 else 1

-- Nonuniform gaps distinguish the order of levels and the right-child offset.
theorem exact_indices : cantorIndex 2 gaps 2 = ![0, 1, 3, 4, 8, 9, 11, 12] := by
  funext i
  fin_cases i <;> rfl

theorem actual_block_sum (ω : ℝ) :
    processBlock (fun (s : ℤ) (x : ℝ) => (s : ℝ) * x + 1)
      (fun i => (cantorTimes 2 gaps 2 0 i : ℤ)) ω = 48 * ω + 8 := by
  simp only [processBlock, cantorTimes, zero_add, Int.cast_natCast]
  change (∑ i : Fin 8, ((cantorIndex 2 gaps 2 i : ℝ) * ω + 1)) = _
  rw [exact_indices]
  norm_num [Fin.sum_univ_succ]
  ring

def stretch (n : ℤ) : ℤ := n + n / 2

theorem stretch_strictMono : StrictMono stretch := by
  intro a b hab
  unfold stretch
  omega

theorem mapped_block_sum (ω : ℝ) :
    processBlock (fun (s : ℤ) (x : ℝ) => (s : ℝ) * x + 1)
      (fun i => stretch (cantorTimes 2 gaps 2 0 i)) ω = 70 * ω + 8 := by
  simp only [processBlock, cantorTimes, zero_add]
  change (∑ i : Fin 8, ((stretch (cantorIndex 2 gaps 2 i) : ℝ) * ω + 1)) = _
  rw [exact_indices]
  norm_num [Fin.sum_univ_succ, stretch]
  ring

theorem irregular_gap_bound (a : ℤ) (n : ℕ) : stretch a + n ≤ stretch (a + n) :=
  strictMono_int_gap stretch_strictMono a n

theorem even_sample_geometry :
    cantorGapMass (geometricCantorGap (1 / 2) 256 3) 3 = 42 ∧
    cantorLeafSize 256 (geometricCantorGap (1 / 2) 256 3) 3 = 26 ∧
    cantorCount (cantorLeafSize 256 (geometricCantorGap (1 / 2) 256 3) 3) 3 = 208 ∧
    cantorSpan (cantorLeafSize 256 (geometricCantorGap (1 / 2) 256 3) 3)
      (geometricCantorGap (1 / 2) 256 3) 3 = 250 := by
  norm_num [cantorGapMass, cantorLeafSize, cantorCount, cantorSpan, geometricCantorGap,
    cantorGapTarget, cantorGapScale, Finset.sum_range_succ]

-- A nondivisible sample length: seven unused endpoints are counted, not lost
-- by pretending that A is a multiple of the number of leaves.
theorem odd_sample_geometry :
    cantorLeafSize 257 (geometricCantorGap (1 / 2) 257 3) 3 = 26 ∧
    (257 - cantorGapMass (geometricCantorGap (1 / 2) 257 3) 3) % 2 ^ 3 = 7 := by
  have h0 : ⌊(2313 / 128 : ℝ)⌋₊ = 18 := by
    apply (Nat.floor_eq_iff (by norm_num)).mpr
    norm_num
  have h1 : ⌊(771 / 128 : ℝ)⌋₊ = 6 := by
    apply (Nat.floor_eq_iff (by norm_num)).mpr
    norm_num
  have h2 : ⌊(771 / 256 : ℝ)⌋₊ = 3 := by
    apply (Nat.floor_eq_iff (by norm_num)).mpr
    norm_num
  norm_num [cantorGapMass, cantorLeafSize, geometricCantorGap,
    cantorGapTarget, cantorGapScale, Finset.sum_range_succ]
  rw [h0, h1, h2]
  norm_num

theorem concrete_retention :
    let K := cantorSet (cantorLeafSize 257 (geometricCantorGap (1 / 2) 257 3) 3)
      (geometricCantorGap (1 / 2) 257 3) 3
    K ⊆ Finset.range 257 ∧ 257 ≤ 2 * K.card := by
  exact geometricCantor_set_spec (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

theorem floor_gap_lower :
    cantorGapTarget (1 / 2) 256 3 2 / 2 ≤ (geometricCantorGap (1 / 2) 256 3 2 : ℝ) := by
  exact geometricCantorGap_lower (by norm_num) (by norm_num)
    (by norm_num [cantorGapScale]) 2

-- No retention claim is made without the depth budget.
example : cantorCount (cantorLeafSize 3 (fun _ => 0) 2) 2 = 0 := by
  norm_num [cantorCount, cantorLeafSize, cantorGapMass]

example (gap : ℕ → ℕ) (depth : ℕ) : cantorSet 0 gap depth = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [cantorSet_card, cantorCount_eq, mul_zero]

example : cantorGeometricRatio (1 / 2) = 1 / 2 := by
  norm_num [cantorGeometricRatio, Real.rpow_neg_one]

#print axioms actual_block_sum
#print axioms mapped_block_sum
#print axioms irregular_gap_bound
#print axioms even_sample_geometry
#print axioms odd_sample_geometry
#print axioms concrete_retention
#print axioms floor_gap_lower

end
end CantorExample
