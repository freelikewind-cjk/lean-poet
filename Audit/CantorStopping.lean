import PoetFormal.StoppedCantorSource

open PoetFormal
open scoped BigOperators

#print axioms cantorGapTarget_root_bounds
#print axioms cantorGapTarget_root_le_of_half
#print axioms geometricCantorClipLevel_root_le_of_half
#print axioms finiteCantorSubset_complement_root_gap
#print axioms finiteCantorSubset_complement_lower
#print axioms geometricCantorClipLevel_previous_bound
#print axioms cantorRemainder_root_clip_step
#print axioms exists_cantorDepthAtScale
#print axioms cantorDepthAtScale_spec
#print axioms cantorDepthAtScale_min
#print axioms cantorDepthAtScale_zero_iff
#print axioms cantorDepthAtScale_pos
#print axioms cantorDepthAtScale_mono
#print axioms cantorDepthAtScale_double_lt
#print axioms cantorDepthAtScale_ratio
#print axioms cantorDepthAtScale_budget
#print axioms cantorDepthAtScale_baseline
#print axioms scaledCantorRemainder_eq
#print axioms scaledCantorRemainder_antitone
#print axioms scaledCantorDepths_antitone
#print axioms scaledCantor_budget
#print axioms scaledCantor_exists_stop
#print axioms scaledCantorStop_spec
#print axioms scaledCantorStop_before
#print axioms scaledCantorStop_budget
#print axioms scaledCantorStop_card_bound
#print axioms scaledCantorStop_le_depth
#print axioms scaledCantorStop_baseline
#print axioms scaledCantorStop_adjacent_lower
#print axioms stoppedCantorClipLevel_eq
#print axioms stoppedCantorClipLevel_pos
#print axioms stoppedCantorClipLevel_antitone
#print axioms stoppedCantorClipLevel_previous_bound
#print axioms stoppedCantorClipLevel_tail_lower
#print axioms stoppedCantorClipLevel_terminal_bound
#print axioms stoppedCantor_sum
#print axioms stoppedCantorChange_logLaplace
#print axioms stoppedCantorTerminal_logLaplace

namespace CantorStoppingExample
noncomputable section

def times : Finset ℤ := (Finset.range 1024).image (fun n : ℕ => 3 * (n : ℤ) - 7)

theorem times_card : times.card = 1024 := by
  rw [times, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    change 3 * (a : ℤ) - 7 = 3 * (b : ℤ) - 7 at hab
    omega

theorem depth_1024 : cantorDepthAtScale 1024 64 (by norm_num) = 4 := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · norm_num
  · intro n hn
    interval_cases n <;> norm_num

theorem depth_192 : cantorDepthAtScale 192 64 (by norm_num) = 2 := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · norm_num
  · intro n hn
    interval_cases n <;> norm_num

theorem first_remainder : (scaledCantorRemainder times (1 / 2) 64 (by norm_num) 1).card = 192 := by
  change (times \ finiteCantorSubset times (1 / 2)
    (cantorDepthAtScale times.card 64 (by norm_num))).card = 192
  rw [Finset.card_sdiff_of_subset (finiteCantorSubset_subset (by norm_num) (by norm_num) _ _),
    finiteCantorSubset_card, times_card, depth_1024]
  norm_num [cantorLeafSize, cantorGapMass, Finset.sum_range_succ,
    geometricCantorGap, cantorGapTarget, cantorGapScale, cantorCount]

theorem second_remainder : (scaledCantorRemainder times (1 / 2) 64 (by norm_num) 2).card = 28 := by
  change ((scaledCantorRemainder times (1 / 2) 64 (by norm_num) 1) \
    finiteCantorSubset (scaledCantorRemainder times (1 / 2) 64 (by norm_num) 1) (1 / 2)
      (cantorDepthAtScale (scaledCantorRemainder times (1 / 2) 64 (by norm_num) 1).card 64 (by norm_num))).card = 28
  rw [Finset.card_sdiff_of_subset (finiteCantorSubset_subset (by norm_num) (by norm_num) _ _),
    finiteCantorSubset_card, first_remainder, depth_192]
  norm_num [cantorLeafSize, cantorGapMass, Finset.sum_range_succ,
    geometricCantorGap, cantorGapTarget, cantorGapScale, cantorCount]

theorem stop_two : scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    times (by norm_num : 8 ≤ 64) = 2 := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · norm_num [second_remainder]
  · intro n hn
    interval_cases n
    · norm_num [scaledCantorRemainder, times_card]
    · norm_num [first_remainder]

theorem actual_depths :
    scaledCantorDepths times (1 / 2) 64 (by norm_num) 0 = 4 ∧
    scaledCantorDepths times (1 / 2) 64 (by norm_num) 1 = 2 ∧
    scaledCantorDepths times (1 / 2) 64 (by norm_num) 2 = 0 := by
  simp only [scaledCantorDepths, show scaledCantorRemainder times (1 / 2) 64 (by norm_num) 0 = times from rfl,
    times_card, first_remainder, second_remainder, depth_1024, depth_192, true_and]
  exact (cantorDepthAtScale_zero_iff _ _ _).mpr (by norm_num)

theorem root_levels :
    stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times (by norm_num : 8 ≤ 64) 1 1 0 = 69 ∧
    stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times (by norm_num : 8 ≤ 64) 1 1 1 = 16 ∧
    stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times (by norm_num : 8 ≤ 64) 1 1 2 = 9 / 2 := by
  norm_num [stoppedCantorClipLevel, stop_two, actual_depths.1, actual_depths.2.1, actual_depths.2.2,
    show scaledCantorRemainder times (1 / 2) 64 (by norm_num) 0 = times from rfl,
    times_card, first_remainder, second_remainder, geometricCantorClipLevel, cantorGapTarget, cantorGapScale]

theorem stopped_levels_frozen :
    stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times (by norm_num : 8 ≤ 64) 1 1 7 = 9 / 2 := by
  have h := root_levels.2.2
  simpa only [stoppedCantorClipLevel, stop_two, show min 7 2 = 2 from rfl, min_self] using h

theorem actual_baselines (j : ℕ) (hj : j < 2) :
    2 ≤ cantorGapScale (1 / 2) * (scaledCantorRemainder times (1 / 2) 64 (by norm_num) j).card /
      (2 : ℝ) ^ scaledCantorDepths times (1 / 2) 64 (by norm_num) j := by
  exact scaledCantorStop_baseline (by norm_num) (by norm_num) times (by norm_num)
    (by norm_num [cantorGapScale]) (by simpa only [stop_two] using hj)

theorem no_extraction_at_threshold (s : Finset ℤ) (hs : s.card ≤ 64) :
    scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s (by norm_num : 8 ≤ 64) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.find_min' (scaledCantor_exists_stop (by norm_num) (by norm_num) s (by norm_num : 8 ≤ 64)) hs

theorem actual_exact_decomposition {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (X : ℤ → Ω → ℝ) (ω : Ω) :
    let depths := scaledCantorDepths times (1 / 2) 64 (by norm_num)
    let M := stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times (by norm_num : 8 ≤ 64) 1 1
    clippedFiniteSum μ X 69 times ω =
      (∑ j ∈ Finset.range 2, adaptiveCantorPiece μ X times (1 / 2) depths M j ω) +
      (∑ j ∈ Finset.range 2, adaptiveCantorChange μ X times (1 / 2) depths M j ω) +
      adaptiveCantorTerminal μ X times (1 / 2) depths M 2 ω := by
  have h := stoppedCantor_sum μ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) X times
    (by norm_num : 8 ≤ 64) 1 1 ω
  dsimp only at h ⊢
  simpa only [stop_two, root_levels.1] using h

open MeasureTheory

theorem source_change_nonzero_t {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} (hX : ∀ z, Measurable (X z))
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-x))) :
    blockLogLaplace μ (adaptiveCantorChange μ X times (1 / 2)
      (scaledCantorDepths times (1 / 2) 64 (by norm_num))
      (stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times
        (by norm_num : 8 ≤ 64) 1 1) 0) (1 / 1000000) ≤
      16 * (1 / 1000000 : ℝ) ^ 2 * 192 ^ 2 * 769 * tailL4Budget 1 1 * Real.exp (-13 / 4) := by
  have h := stoppedCantorChange_logLaplace μ hX (q := 1 / 2) (r := 1) (rt := 1) (ct := 1)
    (t := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Real.rpow_one, neg_one_mul] using htail) times (by norm_num : 8 ≤ 64)
    (by norm_num [cantorGapScale]) (j := 0) (by norm_num [stop_two])
    (by norm_num [first_remainder, cantorGapScale])
  norm_num [first_remainder, cantorGapScale] at h ⊢
  exact h

theorem source_terminal_nonzero_t {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-x)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-(k : ℝ))) :
    blockLogLaplace μ (adaptiveCantorTerminal μ X times (1 / 2)
      (scaledCantorDepths times (1 / 2) 64 (by norm_num))
      (stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) times
        (by norm_num : 8 ≤ 64) 1 1) 2) (1 / 2048) ≤
      (1 / 2048 : ℝ) ^ 2 * (28 * ∑' z : ℤ, Mixing.covarianceEnvelope (tailL4Budget 1 1) 1 1 z) := by
  have h := stoppedCantorTerminal_logLaplace μ hs hX (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
    (t := 1 / 2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Real.rpow_one, neg_one_mul] using htail)
    (by simpa only [Real.rpow_one, neg_one_mul] using hmix) times (by norm_num : 8 ≤ 64)
    (by norm_num [cantorGapScale])
  simpa only [stop_two, second_remainder, Nat.cast_ofNat] using h

#print axioms times_card
#print axioms depth_1024
#print axioms depth_192
#print axioms first_remainder
#print axioms second_remainder
#print axioms stop_two
#print axioms actual_depths
#print axioms root_levels
#print axioms stopped_levels_frozen
#print axioms actual_baselines
#print axioms no_extraction_at_threshold
#print axioms actual_exact_decomposition
#print axioms source_change_nonzero_t
#print axioms source_terminal_nonzero_t

end
end CantorStoppingExample
