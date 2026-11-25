import PoetFormal.FactorMoments

open MeasureTheory PoetFormal
open scoped BigOperators

#print axioms square_average_sq_le_fourth_average
#print axioms column_square_average_tail
#print axioms column_square_average_scaled_tail

-- Arbitrary perfect dependence: every entry is the SAME random variable.
-- This would not satisfy a nondegenerate independent-entry premise.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hi : Integrable (fun ω => g ω ^ 4) μ)
    (h : ∫ ω, g ω ^ 4 ∂μ ≤ 1) :
    μ.real {ω | (2 : ℝ) < g ω ^ 2} ≤ 3 / 4 := by
  have htail := column_square_average_tail μ (n := 2) (m := 3) (by norm_num)
    (fun _ _ ω => g ω) (by intro s t; exact hi) (a := 2) (by norm_num)
    (M := 1) (by intro s t; exact h)
  norm_num at htail ⊢
  exact htail

-- No columns means an empty failure event, even for nonzero observations.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin 2 → Fin 0 → Ω → ℝ) :
    μ.real {ω | ∃ t, (1 : ℝ) < (∑ s, Z s t ω ^ 2) / 2} = 0 := by
  simp
