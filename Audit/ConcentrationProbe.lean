import PoetFormal.Concentration

#check PoetFormal.psi1_centered
#check PoetFormal.psi2_as_psi1
#check PoetFormal.mean_bernstein
#print axioms bernstein_subExponential
#print axioms HasOrliczPsi2Bound.mul
#print axioms PoetFormal.psi1_centered
#print axioms PoetFormal.psi2_as_psi1
#print axioms PoetFormal.mean_bernstein
#print axioms PoetFormal.bernsteinTail_deviationScale

open MeasureTheory

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasOrliczPsi1Bound (fun _ : Ω => (0 : ℝ)) μ 1 := by
  exact (hasOrliczPsi1Bound_const_iff 0 (by norm_num)).mpr (by norm_num)
