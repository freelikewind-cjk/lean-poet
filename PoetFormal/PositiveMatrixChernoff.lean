import PoetFormal.PositiveMatrixMgf

/-! # Independent positive-matrix trace exponential bound

This is the independent comparison side of the pending mixing-moment argument.
The mean norm, rather than a sum of individual norms, controls the exponent.
-/
open MeasureTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem positive_matrix_trace_mgf {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {R l v : ℝ}
    (hR : 0 < R) (hl : 0 ≤ l)
    (hind : RMT.MatrixBernsteinIndependent X μ)
    (hi : ∀ i, Integrable (X i) μ)
    (hpos : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    (hnorm : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hmean : ‖∑ i, ∫ ω, X i ω ∂μ‖ ≤ v) :
    RMT.matrixBernsteinTraceMgf μ X l ≤
      (n : ℝ) * Real.exp (((Real.exp (l * R) - 1) / R) * v) := by
  let q := (Real.exp (l * R) - 1) / R
  let V := ∑ i, ∫ ω, X i ω ∂μ
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl hR.le))) hR.le
  have hsym : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian :=
    fun i => (hpos i).mono fun _ h => h.isHermitian
  have hVi : ∀ i, (∫ ω, X i ω ∂μ).PosSemidef :=
    fun i => Matrix.integral_posSemidef_of_ae (hi i) (hpos i)
  have hV : V.PosSemidef := Matrix.posSemidef_sum Finset.univ fun i _ => hVi i
  have hexp : ∀ i, Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ :=
    fun i => RMT.matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
      (K := R) i (hi i) (hnorm i)
  have hmgfpos : ∀ i, (RMT.matrixBernsteinIndividualMgf μ X l i).PosDef :=
    fun i => RMT.matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian i (hsym i) (hexp i)
  have hlog : RMT.matrixBernsteinLogMgfSum μ X l ≤ q • V := by
    have hterm : ∀ i, CFC.log (RMT.matrixBernsteinIndividualMgf μ X l i) ≤
        q • ∫ ω, X i ω ∂μ := by
      intro i
      have hm := positive_matrix_individual_mgf (X i) hR hl (hi i) (hpos i) (hnorm i)
      have hh := Matrix.cfc_log_le_log_of_le_posDef (hmgfpos i) hm
      have he : CFC.log (NormedSpace.exp (q • ∫ ω, X i ω ∂μ)) =
          q • ∫ ω, X i ω ∂μ := CFC.log_exp _
        (ha := (hVi i).isHermitian.smul (by rw [isSelfAdjoint_iff]; simp))
      exact hh.trans_eq he
    simpa only [RMT.matrixBernsteinLogMgfSum, V, Finset.smul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i)
  have hrec := RMT.matrixBernstein_lieb_recursion_of_independent μ X (l := l) hind hi hsym hnorm
    (RMT.matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
      hi hsym hnorm)
  have hlogsym := RMT.matrixBernsteinLogMgfSum_isHermitian μ X l hmgfpos
  calc
    RMT.matrixBernsteinTraceMgf μ X l ≤ Matrix.trace (NormedSpace.exp (q • V)) :=
      hrec.trans (Matrix.trace_exp_monotone_of_le hlogsym
        (hV.isHermitian.smul (by rw [isSelfAdjoint_iff]; simp)) hlog)
    _ ≤ (n : ℝ) * Real.exp (q * ‖V‖) :=
      RMT.trace_exp_smul_le_card_mul_exp_mul_norm_of_isHermitian hV.isHermitian hq
    _ ≤ (n : ℝ) * Real.exp (q * v) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean hq)) (Nat.cast_nonneg n)

end
end PoetFormal
