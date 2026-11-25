import PoetFormal.CantorCoverage

open PoetFormal
open scoped BigOperators

#print axioms extendFiniteTimes_apply
#print axioms extendFiniteTimes_strictMono
#print axioms finiteTimeEmbedding_strictMono
#print axioms finiteTimeEmbedding_apply
#print axioms finiteTimeEmbedding_mem
#print axioms finiteTimeEmbedding_image
#print axioms finiteTimeEmbedding_sum
#print axioms finiteTimeEmbedding_gap
#print axioms finiteCantorTimes_injective
#print axioms finiteCantorSubset_card
#print axioms finiteCantorSubset_subset
#print axioms finiteCantorSubset_half
#print axioms finiteCantorSubset_complement_half
#print axioms finiteCantorSubset_sum
#print axioms finiteCantorSubset_sum_split
#print axioms finiteCantorSubset_processBlock
#print axioms finiteCantorSubset_logLaplace
#print axioms cantorRemainder_antitone
#print axioms cantorRemainder_subset
#print axioms cantorPiece_subset_remainder
#print axioms cantorPieces_disjoint
#print axioms cantorPiece_disjoint_terminal
#print axioms cantorRemainder_step_half
#print axioms cantorRemainder_card_step
#print axioms cantorRemainder_card_le
#print axioms cantorCoverage_sum
#print axioms cantorCoverage_card

namespace CantorCoverageExample
noncomputable section

def irregularTimes : Fin 3 → ℤ := ![-7, 3, 20]

theorem irregular_strictMono : StrictMono irregularTimes := by decide

theorem extended_values :
    extendFiniteTimes (by norm_num : 0 < 3) irregularTimes (-3) = -10 ∧
    extendFiniteTimes (by norm_num : 0 < 3) irregularTimes (-1) = -8 ∧
    extendFiniteTimes (by norm_num : 0 < 3) irregularTimes 0 = -7 ∧
    extendFiniteTimes (by norm_num : 0 < 3) irregularTimes 1 = 3 ∧
    extendFiniteTimes (by norm_num : 0 < 3) irregularTimes 2 = 20 ∧
    extendFiniteTimes (by norm_num : 0 < 3) irregularTimes 3 = 21 ∧
    extendFiniteTimes (by norm_num : 0 < 3) irregularTimes 5 = 23 := by
  norm_num [extendFiniteTimes, irregularTimes]

theorem irregular_extension_strictMono :
    StrictMono (extendFiniteTimes (by norm_num : 0 < 3) irregularTimes) :=
  extendFiniteTimes_strictMono (by norm_num) irregular_strictMono

theorem irregular_sum_preserved :
    ∑ i : Fin ({-7, 3, 20} : Finset ℤ).card,
      (finiteTimeEmbedding {-7, 3, 20} (i : ℕ)) ^ 2 = 458 := by
  have h := finiteTimeEmbedding_sum ({-7, 3, 20} : Finset ℤ) (fun z => z ^ 2)
  norm_num at h
  exact h

theorem empty_embedding (z : ℤ) : finiteTimeEmbedding ∅ z = z := by
  simp [finiteTimeEmbedding]

def spreadTimes : Finset ℤ := (Finset.range 256).image (fun n : ℕ => 3 * (n : ℤ) - 7)

theorem spread_card : spreadTimes.card = 256 := by
  rw [spreadTimes, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    change 3 * (a : ℤ) - 7 = 3 * (b : ℤ) - 7 at hab
    omega

def depths (j : ℕ) : ℕ := if j = 0 then 3 else if j = 1 then 1 else 0

theorem first_remainder : (cantorRemainder spreadTimes (1 / 2) depths 1).card = 48 := by
  rw [cantorRemainder_card_step (by norm_num) (by norm_num) spreadTimes depths 0]
  norm_num [cantorRemainder, spread_card, depths, cantorLeafSize, cantorGapMass,
    Finset.sum_range_succ, geometricCantorGap, cantorGapTarget, cantorGapScale, cantorCount]

theorem second_remainder : (cantorRemainder spreadTimes (1 / 2) depths 2).card = 4 := by
  have hf : ⌊(9 / 2 : ℝ)⌋₊ = 4 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [cantorRemainder_card_step (by norm_num) (by norm_num) spreadTimes depths 1, first_remainder]
  norm_num [depths, cantorLeafSize, cantorGapMass, Finset.sum_range_succ,
    geometricCantorGap, cantorGapTarget, cantorGapScale, cantorCount, hf]

theorem third_remainder : cantorRemainder spreadTimes (1 / 2) depths 3 = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [cantorRemainder_card_step (by norm_num) (by norm_num) spreadTimes depths 2, second_remainder]
  norm_num [depths, cantorLeafSize, cantorGapMass, cantorCount]

theorem three_valid_steps (j : ℕ) (hj : j < 3) :
    4 * 2 ^ depths j ≤ (cantorRemainder spreadTimes (1 / 2) depths j).card := by
  interval_cases j
  · norm_num [depths, cantorRemainder, spread_card]
  · norm_num [depths, first_remainder]
  · norm_num [depths, second_remainder]

theorem three_stage_geometric_bound :
    (cantorRemainder spreadTimes (1 / 2) depths 3).card ≤ 32 := by
  have h := cantorRemainder_card_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    spreadTimes depths 3 three_valid_steps
  norm_num [spread_card] at h
  exact h

theorem three_stage_exact_coverage (f : ℤ → ℝ) :
    ∑ z ∈ spreadTimes, f z = ∑ j ∈ Finset.range 3, ∑ z ∈ cantorPiece spreadTimes (1 / 2) depths j, f z := by
  have h := cantorCoverage_sum (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    spreadTimes depths 3 f
  simpa only [third_remainder, Finset.sum_empty, add_zero] using h

theorem first_two_disjoint :
    Disjoint (cantorPiece spreadTimes (1 / 2) depths 0) (cantorPiece spreadTimes (1 / 2) depths 1) :=
  cantorPieces_disjoint (by norm_num) (by norm_num) spreadTimes depths (by norm_num)

#print axioms irregular_strictMono
#print axioms extended_values
#print axioms irregular_extension_strictMono
#print axioms irregular_sum_preserved
#print axioms empty_embedding
#print axioms spread_card
#print axioms first_remainder
#print axioms second_remainder
#print axioms third_remainder
#print axioms three_valid_steps
#print axioms three_stage_geometric_bound
#print axioms three_stage_exact_coverage
#print axioms first_two_disjoint

end
end CantorCoverageExample
