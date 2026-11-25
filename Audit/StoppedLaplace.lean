import PoetFormal.StoppedCantorLaplace
import PoetFormal.CantorAmplitudeSums

open PoetFormal MeasureTheory
open scoped BigOperators

#print axioms dyadic_rpow_factor
#print axioms finite_geometric_sum_le
#print axioms dyadic_size_rpow_sum
#print axioms scaledCantorStop_real_card_bound
#print axioms scaledCantorStop_power_sum
#print axioms scaledCantorStop_change_card_lower
#print axioms cantorScaleDecay_pos
#print axioms cantorDepthAtScale_decay
#print axioms cantorDepthAtScale_inverse_ratio
#print axioms cantorScaleParameter_pos
#print axioms cantorDepthAtScale_parameter
#print axioms cantorRootEnvelope_pos
#print axioms geometricCantorClipLevel_le_rootEnvelope
#print axioms cantorSourceVariance_nonneg
#print axioms cantorPieceVariance_nonneg
#print axioms finiteCantorSubset_scaled_logLaplace
#print axioms stoppedCantorPiece_logLaplace
#print axioms cantorComponentRegularizer_pos
#print axioms stoppedCantorVariance_nonneg
#print axioms stoppedCantorAmplitude_pos
#print axioms stoppedCantorAmplitude_sq_ge
#print axioms stoppedCantorScale_nonneg
#print axioms stoppedCantorComponent_logLaplace
#print axioms stoppedCantor_logLaplace_of_source
#print axioms sqrt_add_le_sum_sqrt
#print axioms sqrt_geometric_sum_le
#print axioms cantorComponentRegularizer_sqrt_sum_le
#print axioms stoppedCantorAmplitude_sum_le

namespace StoppedLaplaceExample
noncomputable section

def times : Finset ℤ := (Finset.range 256).image (fun n : ℕ => 3 * (n : ℤ) - 7)

theorem times_card : times.card = 256 := by
  rw [times, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    change 3 * (a : ℤ) - 7 = 3 * (b : ℤ) - 7 at hab
    omega

theorem chosen_depth : cantorDepthAtScale 256 64 (by norm_num) = 2 := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · norm_num
  · intro n hn
    interval_cases n <;> norm_num

theorem remainder_card : (scaledCantorRemainder times (1 / 2) 64 (by norm_num) 1).card = 36 := by
  change (times \ finiteCantorSubset times (1 / 2) (cantorDepthAtScale times.card 64 (by norm_num))).card = 36
  rw [Finset.card_sdiff_of_subset (finiteCantorSubset_subset (by norm_num) (by norm_num) _ _),
    finiteCantorSubset_card, times_card, chosen_depth]
  norm_num [cantorLeafSize, cantorGapMass, Finset.sum_range_succ,
    geometricCantorGap, cantorGapTarget, cantorGapScale, cantorCount]

theorem stop_one : scaledCantorStop (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    times (by norm_num : 8 ≤ 64) = 1 := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · norm_num [remainder_card]
  · intro n hn
    have hn0 : n = 0 := by omega
    subst n
    norm_num [scaledCantorRemainder, times_card]

theorem root_level : stoppedCantorClipLevel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    times (by norm_num : 8 ≤ 64) 1 1 0 = 21 := by
  norm_num [stoppedCantorClipLevel, stop_one, scaledCantorDepths,
    scaledCantorRemainder, times_card, chosen_depth, geometricCantorClipLevel, cantorGapTarget, cantorGapScale]

theorem common_decay : cantorScaleDecay (1 / 2) 1 1 1 64 = 1 / 2 := by
  norm_num [cantorScaleDecay, cantorGapScale]

theorem chosen_parameter : cantorScaleParameter (1 / 2) 1 1 1 1 256 64 = 1 / 16384 := by
  norm_num [cantorScaleParameter, cantorWindowCoefficient, cantorWindowConstant, cantorLeafWindowConstant,
    cantorGapScale, Real.rpow_neg_one, Real.rpow_ofNat]

theorem total_scale : (∑ i, stoppedCantorScale (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    times (by norm_num : 8 ≤ 64) 1 1 1 1 i) = 562048 / 13 := by
  simp only [Fintype.sum_sum_type, stoppedCantorScale, Fintype.sum_unique]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (cantorScaleParameter (1 / 2) 1 1 1 1 (scaledCantorRemainder times (1 / 2) 64 (by norm_num) j).card 64)⁻¹)]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    cantorChangeScale (1 / 2) 1 1 1 (scaledCantorRemainder times (1 / 2) 64 (by norm_num) (j + 1)).card)]
  norm_num [stop_one, Finset.sum_range_succ,
    show scaledCantorRemainder times (1 / 2) 64 (by norm_num) 0 = times from rfl, times_card, chosen_parameter,
    remainder_card, cantorChangeScale, cantorTerminalScale, cantorRootEnvelope, cantorGapScale]

theorem both_parameter_signs :
    |(1 / 100000 : ℝ)| * (∑ i, stoppedCantorScale (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      times (by norm_num : 8 ≤ 64) 1 1 1 1 i) < 1 ∧
    |(-1 / 100000 : ℝ)| * (∑ i, stoppedCantorScale (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      times (by norm_num : 8 ≤ 64) 1 1 1 1 i) < 1 := by
  simp only [total_scale]
  norm_num

theorem geometric_card_sum :
    (∑ j ∈ Finset.range 2, ((scaledCantorRemainder times (1 / 2) 64 (by norm_num) j).card : ℝ)) ≤ 512 := by
  have h := scaledCantorStop_power_sum (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    times (by norm_num : 8 ≤ 64) (e := 1) (by norm_num)
  norm_num only [stop_one, times_card, Real.rpow_one, Nat.cast_ofNat] at h
  exact h

theorem exact_regularizer : (∑ i : AdaptiveCantorIndex 1, Real.sqrt (cantorComponentRegularizer i)) = 3 := by
  norm_num [Fintype.sum_sum_type, cantorComponentRegularizer]

theorem zero_depth_regularizer : (∑ i : AdaptiveCantorIndex 0, Real.sqrt (cantorComponentRegularizer i)) = 1 := by
  simp [Fintype.sum_sum_type, cantorComponentRegularizer]

theorem complete_source_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-x)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-(k : ℝ)))
    {t : ℝ} (ht : |t| ≤ 1 / 100000) :
    blockLogLaplace μ (clippedFiniteSum μ X 21 times) t ≤
      (∑ i, stoppedCantorAmplitude (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        times (by norm_num : 8 ≤ 64) 1 1 1 1 i) ^ 2 * t ^ 2 / (1 - |t| * (562048 / 13)) := by
  have hwindow : |t| * (∑ i, stoppedCantorScale (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      times (by norm_num : 8 ≤ 64) 1 1 1 1 i) < 1 := by
    rw [total_scale]
    nlinarith only [ht]
  have h := stoppedCantor_logLaplace_of_source μ hs hX (q := 1 / 2) (c := 1) (r := 1) (ct := 1) (rt := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simpa only [Real.rpow_one, neg_one_mul] using htail)
    (by simpa only [Real.rpow_one, neg_one_mul] using hmix) times (by norm_num : 8 ≤ 64)
    (by norm_num [cantorGapScale]) hwindow
  simpa only [root_level, total_scale] using h

#print axioms times_card
#print axioms chosen_depth
#print axioms remainder_card
#print axioms stop_one
#print axioms root_level
#print axioms common_decay
#print axioms chosen_parameter
#print axioms total_scale
#print axioms both_parameter_signs
#print axioms geometric_card_sum
#print axioms exact_regularizer
#print axioms zero_depth_regularizer
#print axioms complete_source_bound

end
end StoppedLaplaceExample
