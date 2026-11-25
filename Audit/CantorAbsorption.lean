import PoetFormal.CantorAbsorbedLaplace

open PoetFormal
open scoped BigOperators

#print axioms clippedLevelError_factor
#print axioms clippedSeparationError_factor
#print axioms clippedLevelError_absorbed
#print axioms clippedSeparationError_absorbed
#print axioms cantorSquareMass_succ
#print axioms cantorSquareMass_le
#print axioms cantorNodeError_absorbed
#print axioms cantorAccumulatedError_absorbed
#print axioms geometric_scale_power_le
#print axioms geometric_scale_child_ratio
#print axioms harmonic_geometric_power_le
#print axioms harmonic_window_exponent
#print axioms cantor_child_weight_eq
#print axioms geometricCantor_child_weight_le
#print axioms geometricCantor_child_scale_ratio
#print axioms cantorWindowConstant_pos
#print axioms geometricCantor_child_envelope
#print axioms cantorGapTarget_step_lower
#print axioms cantorWindowCoefficient_pos
#print axioms geometricCantor_next_tail_lower
#print axioms geometricCantor_separation_power_lower
#print axioms geometricCantor_node_envelopes
#print axioms cantorDecayExponent_pos
#print axioms geometricCantor_decay_bounds
#print axioms geometricCantor_accumulated_absorbed
#print axioms cantor_root_window
#print axioms cantorLeafSize_le_real
#print axioms cantorGapTarget_leaf_upper
#print axioms cantorLeafWindowConstant_pos
#print axioms geometricCantor_leaf_envelope
#print axioms reciprocal_scale_window
#print axioms geometricCantor_leaf_window
#print axioms harmonic_leaf_exponent
#print axioms cantorAdmissibleParameter_pos
#print axioms cantorAdmissibleParameter_harmonic
#print axioms mapped_geometricCantor_absorbed_logLaplace
#print axioms geometricCantor_absorbed_half_sample

namespace CantorAbsorptionExample
noncomputable section

-- Seven internal nodes have squared child mass 252, not 7 times 12^2.
theorem square_mass : cantorSquareMass 3 3 = 252 := by
  norm_num [cantorSquareMass, Finset.sum_range_succ, cantorCount]

theorem negative_scale :
    ((1 / 2 : ℝ) ^ 3 + 1 / 8) ^ (-1 : ℝ) ≤
      max 1 ((2 : ℝ) ^ (-1 : ℝ)) * (2 : ℝ) ^ 3 := by
  exact geometric_scale_power_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 3

theorem positive_scale :
    ((1 / 4 : ℝ) ^ 3 + 1 / 8) ^ (1 : ℝ) ≤
      max 1 ((2 : ℝ) ^ (1 : ℝ)) * (2 : ℝ) ^ 3 := by
  exact geometric_scale_power_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 3

theorem concrete_window : cantorAdmissibleParameter (1 / 2) 1 1 1 1 256 3 = 1 / 16384 := by
  norm_num [cantorAdmissibleParameter, cantorWindowCoefficient, cantorWindowConstant,
    cantorLeafWindowConstant, cantorGapScale, Real.rpow_two]

theorem concrete_decay : cantorDecayExponent (1 / 2) 1 1 1 256 3 = 1 / 2 := by
  norm_num [cantorDecayExponent, cantorGapScale]

theorem actual_level (j : ℕ) :
    geometricCantorClipLevel (1 / 2) 1 1 256 3 j = 3 + 16 * (1 / 4 : ℝ) ^ j := by
  norm_num [geometricCantorClipLevel, cantorGapTarget, cantorGapScale]
  ring

theorem endpoint_envelopes (j : ℕ) (hj : j < 3) :
    let n := cantorCount (cantorLeafSize 256 (geometricCantorGap (1 / 2) 256 3) 3) (3 - (j + 1))
    let M := geometricCantorClipLevel (1 / 2) 1 1 256 3
    (|(1 / 16384 : ℝ)| * (n * (2 * M j)) ≤ 1 * M (j + 1) ^ (1 : ℝ) / 4) ∧
      (4 * |(1 / 16384 : ℝ)| * n * M j ≤
        1 * (geometricCantorGap (1 / 2) 256 3 j + 1 : ℕ) ^ (1 : ℝ) / 2) := by
  apply geometricCantor_node_envelopes (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [cantorGapScale]) (by norm_num) _ hj
  norm_num [cantorWindowConstant, cantorWindowCoefficient, cantorGapScale]

theorem endpoint_leaf :
    |(1 / 16384 : ℝ)| * (cantorLeafSize 256 (geometricCantorGap (1 / 2) 256 3) 3 *
      (2 * geometricCantorClipLevel (1 / 2) 1 1 256 3 3)) ≤ 1 := by
  apply geometricCantor_leaf_window (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cantorGapScale])
  norm_num [cantorLeafWindowConstant, cantorGapScale, Real.rpow_two]

-- This nonzero parameter instantiates the complete accumulated-error theorem.
theorem actual_accumulated_error :
    let gap := geometricCantorGap (1 / 2) 256 3
    let leaf := cantorLeafSize 256 gap 3
    let M := geometricCantorClipLevel (1 / 2) 1 1 256 3
    cantorAccumulatedError leaf gap M 1 1 1 1 (1 / 16384) 3 ≤
      8 * (1 / 16384 : ℝ) ^ 2 * (cantorCount leaf 3 : ℝ) ^ 2 *
        (M 0 * tailL4Budget 1 1 + M 0 ^ 2) * Real.exp (-(1 / 2 : ℝ)) := by
  have h := geometricCantor_accumulated_absorbed (q := 1 / 2) (c := 1) (r := 1)
    (ct := 1) (rt := 1) (t := 1 / 16384) (A := 256) (depth := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cantorGapScale]) (by norm_num)
    (by norm_num [cantorWindowConstant, cantorWindowCoefficient, cantorGapScale])
  simpa only [concrete_decay] using h

theorem zero_depth_error (leaf : ℕ) (gap : ℕ → ℕ) (M : ℕ → ℝ) (c r ct rt t : ℝ) :
    cantorAccumulatedError leaf gap M c r ct rt t 0 = 0 := rfl

-- The admissible interval cannot collapse when A and the source constants are positive.
theorem nonempty_harmonic_window {γ c r ct rt : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc : 0 < c) (hct : 0 < ct) {A : ℕ} (hA : 0 < A) (depth : ℕ) :
    ∃ t : ℝ, 0 < t ∧ |t| ≤ cantorAdmissibleParameter (cantorGeometricRatio γ) c r ct rt A depth := by
  have hq := cantorGeometricRatio_mem hγ0 hγ1
  have hp := cantorAdmissibleParameter_pos hq.1 hq.2 hc hct r rt hA depth
  exact ⟨_, hp, (abs_of_pos hp).le⟩

#print axioms square_mass
#print axioms negative_scale
#print axioms positive_scale
#print axioms concrete_window
#print axioms concrete_decay
#print axioms actual_level
#print axioms endpoint_envelopes
#print axioms endpoint_leaf
#print axioms actual_accumulated_error
#print axioms zero_depth_error
#print axioms nonempty_harmonic_window

end
end CantorAbsorptionExample
