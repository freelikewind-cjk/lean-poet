import PoetFormal.PositiveMatrixChernoff

/-! # Trace moments from the positive-matrix exponential estimate

The order is arbitrary and the exponential parameter remains free, allowing
logarithmically increasing moment orders in the dependent-block comparison.
-/
open MeasureTheory
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

theorem scalar_pow_le_exponential {x l : ℝ} (hx : 0 ≤ x) (hl : 0 < l) (k : ℕ) :
    x ^ k ≤ ((k.factorial : ℝ) / l ^ k) * Real.exp (l * x) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (l * x) (mul_nonneg hl.le hx) k)
  rw [mul_pow] at h
  calc
    x ^ k ≤ (Real.exp (l * x) * k.factorial) / l ^ k :=
      (le_div_iff₀ (pow_pos hl k)).mpr (by nlinarith only [h])
    _ = ((k.factorial : ℝ) / l ^ k) * Real.exp (l * x) := by ring

theorem positive_matrix_trace_pow_le_exp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {l : ℝ} (hl : 0 < l) (k : ℕ) :
    Matrix.trace (A ^ k) ≤ ((k.factorial : ℝ) / l ^ k) *
      Matrix.trace (NormedSpace.exp (l • A)) := by
  let C : ℝ := k.factorial / l ^ k
  have hc : cfc (fun x : ℝ => x ^ k) A ≤
      cfc (fun x : ℝ => C * Real.exp (l * x)) A := by
    refine (cfc_le_iff _ _ A (ha := (show IsSelfAdjoint A from hA.isHermitian))
      (hf := by fun_prop) (hg := by fun_prop)).mpr ?_
    intro x hx
    exact scalar_pow_le_exponential (spectrum_nonneg_of_nonneg hA.nonneg hx) hl k
  rw [cfc_pow_id (R := ℝ) A k (ha := (show IsSelfAdjoint A from hA.isHermitian)),
    cfc_const_mul (r := C) (f := fun x : ℝ => Real.exp (l * x)) (a := A),
    cfc_comp_const_mul (r := l) (f := Real.exp) (a := A)
      (ha := (show IsSelfAdjoint A from hA.isHermitian)),
    CFC.real_exp_eq_normedSpace_exp (a := l • A)
      (ha := (show IsSelfAdjoint (l • A) from
        hA.isHermitian.smul (by rw [isSelfAdjoint_iff]; simp)))] at hc
  have ht := (Matrix.tracePositiveLinearMap (Fin n) ℝ ℝ).monotone hc
  change Matrix.trace (A ^ k) ≤ Matrix.trace (C • NormedSpace.exp (l • A)) at ht
  simpa only [Matrix.trace_smul, smul_eq_mul] using ht

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem positive_matrix_trace_moment {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {R l v : ℝ}
    (hR : 0 < R) (hl : 0 < l)
    (hind : RMT.MatrixBernsteinIndependent X μ)
    (hi : ∀ i, Integrable (X i) μ)
    (hpos : ∀ i, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    (hnorm : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hmean : ‖∑ i, ∫ ω, X i ω ∂μ‖ ≤ v) (k : ℕ) :
    Integrable (fun ω => Matrix.trace ((RMT.matrixBernsteinSum X ω) ^ k)) μ ∧
    (∫ ω, Matrix.trace ((RMT.matrixBernsteinSum X ω) ^ k) ∂μ) ≤
      ((k.factorial : ℝ) / l ^ k) * (n : ℝ) *
        Real.exp (((Real.exp (l * R) - 1) / R) * v) := by
  let C : ℝ := k.factorial / l ^ k
  have hC : 0 ≤ C := by positivity
  have hsym : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian :=
    fun i => (hpos i).mono fun _ h => h.isHermitian
  have hspos : ∀ᵐ ω ∂μ, (RMT.matrixBernsteinSum X ω).PosSemidef := by
    filter_upwards [ae_all_iff.mpr hpos] with ω hω
    exact Matrix.posSemidef_sum Finset.univ fun i _ => hω i
  have hnonneg : ∀ᵐ ω ∂μ, 0 ≤ Matrix.trace ((RMT.matrixBernsteinSum X ω) ^ k) := by
    filter_upwards [hspos] with ω hω
    have hh : 0 ≤ (RMT.matrixBernsteinSum X ω) ^ k :=
      by
        rw [← cfc_pow_id (R := ℝ) (RMT.matrixBernsteinSum X ω) k
          (ha := (show IsSelfAdjoint (RMT.matrixBernsteinSum X ω) from hω.isHermitian))]
        exact (cfc_nonneg_iff (fun x : ℝ => x ^ k) (RMT.matrixBernsteinSum X ω)
          (ha := (show IsSelfAdjoint (RMT.matrixBernsteinSum X ω) from hω.isHermitian))
          (hf := by fun_prop)).mpr fun x hx =>
            pow_nonneg (spectrum_nonneg_of_nonneg hω.nonneg hx) k
    exact (Matrix.nonneg_iff_posSemidef.mp hh).trace_nonneg
  have hdom : ∀ᵐ ω ∂μ, Matrix.trace ((RMT.matrixBernsteinSum X ω) ^ k) ≤
      C * Matrix.trace (NormedSpace.exp (l • RMT.matrixBernsteinSum X ω)) := by
    filter_upwards [hspos] with ω hω
    exact positive_matrix_trace_pow_le_exp hω hl k
  have hexp := RMT.matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
    (l := l) hi hsym hnorm
  have hsint : Integrable (fun ω => RMT.matrixBernsteinSum X ω) μ :=
    integrable_finsetSum Finset.univ fun i _ => hi i
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => Matrix.trace (A ^ k)) := by fun_prop
  have hiMoment : Integrable (fun ω => Matrix.trace ((RMT.matrixBernsteinSum X ω) ^ k)) μ := by
    refine (hexp.const_mul C).mono' (hcont.comp_aestronglyMeasurable hsint.aestronglyMeasurable) ?_
    filter_upwards [hnonneg,hdom] with ω hn hd
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hd
  refine ⟨hiMoment, ?_⟩
  calc
    _ ≤ ∫ ω, C * Matrix.trace (NormedSpace.exp (l • RMT.matrixBernsteinSum X ω)) ∂μ :=
      integral_mono_ae hiMoment (hexp.const_mul C) hdom
    _ = C * RMT.matrixBernsteinTraceMgf μ X l := integral_const_mul _ _
    _ ≤ C * ((n : ℝ) * Real.exp (((Real.exp (l * R) - 1) / R) * v)) :=
      mul_le_mul_of_nonneg_left (positive_matrix_trace_mgf X hR hl.le hind hi hpos hnorm hmean) hC
    _ = _ := by ring

end Probability
end
end PoetFormal
