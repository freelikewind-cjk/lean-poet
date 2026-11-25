import PoetFormal.MatrixTraceMixing

/-! # Positive-matrix moments under block mixing

Independent copies are constructed on the product of the actual marginal laws.
No independence or independent-copy moment bound is assumed of the source.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := borel _
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) := ⟨rfl⟩

theorem matrix_entry_abs_le_operator_norm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin p) := PiLp.single 2 j 1
  let L := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) A
  have he : (L e) i = A i j := by
    simp only [L, e, PiLp.single, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one, PiLp.toLp_apply]
    rfl
  calc
    |A i j| = ‖(L e) i‖ := by rw [he, Real.norm_eq_abs]
    _ ≤ ‖L e‖ := PiLp.norm_apply_le (L e) i
    _ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
    _ = ‖A‖ := by simp [e, PiLp.norm_single, L, Matrix.cstar_norm_def]

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bounded_matrix_trace_power_integrable {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ)
    (hi : ∀ b, Integrable (X b) μ) (hb : ∀ b, ∀ᵐ ω ∂μ, ‖X b ω‖ ≤ 1) (k : ℕ) :
    Integrable (fun ω => Matrix.trace ((∑ b, X b ω) ^ k)) μ := by
  have hs : Integrable (fun ω => ∑ b, X b ω) μ := integrable_finsetSum Finset.univ fun b _ => hi b
  have hc : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => Matrix.trace (A ^ k)) := by fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Matrix (Fin p) (Fin p) ℝ) (N : ℝ)).exists_bound_of_continuousOn hc.continuousOn
  apply Integrable.of_bound (hc.comp_aestronglyMeasurable hs.aestronglyMeasurable) C
  filter_upwards [ae_all_iff.mpr hb] with ω hω
  apply hC
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (norm_sum_le _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun b _ => hω b)

theorem positive_matrix_mixing_trace_moment {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ)
    (m₁ m₂ : ℕ → MeasurableSpace Ω)
    (h₁ : ∀ i, m₁ i ≤ ‹MeasurableSpace Ω›) (h₂ : ∀ i, m₂ i ≤ ‹MeasurableSpace Ω›)
    (hP : ∀ i (b : Fin N), b.val < i → Measurable[m₁ i] (X b))
    (hF : ∀ b : Fin N, Measurable[m₂ b.val] (X b))
    (hpos : ∀ b, ∀ᵐ ω ∂μ, (X b ω).PosSemidef)
    (hnorm : ∀ b, ∀ᵐ ω ∂μ, ‖X b ω‖ ≤ 1)
    {v α l : ℝ} (hmean : ‖∑ b, ∫ ω, X b ω ∂μ‖ ≤ v)
    (hα : 0 ≤ α) (hmix : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ α)
    (hl : 0 < l) (k : ℕ) :
    Integrable (fun ω => Matrix.trace ((∑ b, X b ω) ^ k)) μ ∧
    (∫ ω, Matrix.trace ((∑ b, X b ω) ^ k) ∂μ) ≤
      ((k.factorial : ℝ) / l ^ k) * p * Real.exp ((Real.exp l - 1) * v) +
        4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * α := by
  let Mat := Matrix (Fin p) (Fin p) ℝ
  have hXM (b : Fin N) : Measurable (X b) := (hF b).mono (h₂ b.val) le_rfl
  have hXi (b : Fin N) : Integrable (X b) μ := Integrable.of_bound (hXM b).aestronglyMeasurable 1 (hnorm b)
  let laws : Fin N → Measure Mat := fun b => μ.map (X b)
  have : ∀ b, IsProbabilityMeasure (laws b) := by intro b; dsimp [laws]; infer_instance
  let ν : Measure (Fin N → Mat) := Measure.pi laws
  let Y : Fin N → (Fin N → Mat) → Mat := fun b ω => ω b
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hYM (b : Fin N) : Measurable (Y b) := measurable_pi_apply b
  have hid (b : Fin N) : IdentDistrib (X b) (Y b) μ ν :=
    ⟨(hXM b).aemeasurable, (hYM b).aemeasurable, (measurePreserving_eval laws b).map_eq.symm⟩
  have hYi (b : Fin N) : Integrable (Y b) ν := (hid b).integrable_snd (hXi b)
  have hYnorm (b : Fin N) : ∀ᵐ ω ∂ν, ‖Y b ω‖ ≤ 1 :=
    (hid b).ae_snd (isClosed_le continuous_norm continuous_const).measurableSet (hnorm b)
  have hYpos (b : Fin N) : ∀ᵐ ω ∂ν, (Y b ω).PosSemidef :=
    (hid b).ae_snd Matrix.posSemidef_is_closed.measurableSet (hpos b)
  have hind : RMT.MatrixBernsteinIndependent Y ν := by
    unfold RMT.MatrixBernsteinIndependent
    exact iIndepFun_pi (μ := laws) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hYmean : ‖∑ b, ∫ ω, Y b ω ∂ν‖ ≤ v := by
    have he : (∑ b, ∫ ω, Y b ω ∂ν) = ∑ b, ∫ ω, X b ω ∂μ :=
      Finset.sum_congr rfl fun b _ => (hid b).integral_eq.symm
    rwa [he]
  have hXentries (b : Fin N) : ∀ᵐ ω ∂μ, ∀ i j, |X b ω i j| ≤ 1 := by
    filter_upwards [hnorm b] with ω hω i j
    exact (matrix_entry_abs_le_operator_norm _ i j).trans hω
  have hYentries (b : Fin N) : ∀ᵐ ω ∂ν, ∀ i j, |Y b ω i j| ≤ 1 := by
    filter_upwards [hYnorm b] with ω hω i j
    exact (matrix_entry_abs_le_operator_norm _ i j).trans hω
  have hcomp := matrix_trace_mixing_independent_comparison X Y m₁ m₂ h₁ h₂ hP hF
    hXentries hYM hYentries hind hid hα hmix k
  have hmoment := (positive_matrix_trace_moment Y (R := 1) (by norm_num) hl hind hYi hYpos hYnorm hYmean k).2
  simp only [RMT.matrixBernsteinSum, mul_one, div_one] at hmoment
  exact ⟨bounded_matrix_trace_power_integrable X hXi hnorm k, by linarith [(abs_le.mp hcomp).2]⟩

end Probability
end
end PoetFormal
