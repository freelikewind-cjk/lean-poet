import PoetFormal.SampleCovariance

open MeasureTheory ProbabilityTheory
open PoetFormal

#check sampleCovariance_entry_failure_le
#print axioms sampleCovariance_eq
#print axioms sampleCovariance_entry_bound
#print axioms sampleSecondMoment_entry_tail
#print axioms sampleMean_entry_tail
#print axioms sampleCovariance_entry_failure_le

-- One observation has exactly zero covariance after sample demeaning.
example {Ω ι : Type*} (X : Fin 1 → Ω → ι → ℝ) (ω : Ω) (i j : ι) :
    sampleCovariance X ω i j = 0 := by
  simp [sampleCovariance, sampleMean]

-- Perfectly correlated coordinates are represented without assuming independence.
example {Ω : Type*} {n : ℕ} (f : Fin n → Ω → ℝ) (ω : Ω) :
    sampleCovariance (fun k ω (_ : Fin 2) => f k ω) ω 0 0 =
    sampleCovariance (fun k ω (_ : Fin 2) => f k ω) ω 0 1 := rfl

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasOrliczPsi1Bound (fun _ : Ω => (0 : ℝ)) μ 1 := by
  exact (hasOrliczPsi1Bound_const_iff 0 (by norm_num)).mpr (by norm_num)
