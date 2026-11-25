import PoetFormal.MatrixMixingMoments

/-! # Spectral tail from positive-matrix mixing moments

This finite-sample inequality retains both the independent-moment contribution
and the complete dependence penalty, ready for block/growth parameter choices.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := borel _
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) := ⟨rfl⟩

theorem real_matrix_posSemidef_pow {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (k : ℕ) : (A ^ k).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  rw [← cfc_pow_id (R := ℝ) A k (ha := (show IsSelfAdjoint A from hA.isHermitian))]
  exact (cfc_nonneg_iff (fun x : ℝ => x ^ k) A
    (ha := (show IsSelfAdjoint A from hA.isHermitian)) (hf := by fun_prop)).mpr
      fun x hx => pow_nonneg (spectrum_nonneg_of_nonneg hA.nonneg hx) k

theorem positive_matrix_norm_le_trace {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ≤ Matrix.trace A := by
  have hn : ‖A‖ = ‖hA.isHermitian.eigenvalues‖ := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hn, hA.isHermitian.trace_eq_sum_eigenvalues]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem positive_matrix_norm_pow_le_trace_pow {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {k : ℕ} (hk : 0 < k) : ‖A‖ ^ k ≤ Matrix.trace (A ^ k) := by
  rw [← CFC.norm_pow ℝ A k (Nat.ne_of_gt hk) (ha := (show IsSelfAdjoint A from hA.isHermitian))]
  exact positive_matrix_norm_le_trace (real_matrix_posSemidef_pow hA k)

theorem positive_matrix_mixing_norm_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p N : ℕ} (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ)
    (m₁ m₂ : ℕ → MeasurableSpace Ω)
    (h₁ : ∀ i, m₁ i ≤ ‹MeasurableSpace Ω›) (h₂ : ∀ i, m₂ i ≤ ‹MeasurableSpace Ω›)
    (hP : ∀ i (b : Fin N), b.val < i → Measurable[m₁ i] (X b))
    (hF : ∀ b : Fin N, Measurable[m₂ b.val] (X b))
    (hpos : ∀ b, ∀ᵐ ω ∂μ, (X b ω).PosSemidef)
    (hnorm : ∀ b, ∀ᵐ ω ∂μ, ‖X b ω‖ ≤ 1)
    {v α l x : ℝ} (hmean : ‖∑ b, ∫ ω, X b ω ∂μ‖ ≤ v)
    (hα : 0 ≤ α) (hmix : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ α)
    (hl : 0 < l) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | x ≤ ‖∑ b, X b ω‖} ≤
      (((k.factorial : ℝ) / l ^ k) * p * Real.exp ((Real.exp l - 1) * v) +
        4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * α) / x ^ k := by
  let f := fun ω => Matrix.trace ((∑ b, X b ω) ^ k)
  have hm := positive_matrix_mixing_trace_moment X m₁ m₂ h₁ h₂ hP hF hpos hnorm hmean hα hmix hl k
  have hspos : ∀ᵐ ω ∂μ, (∑ b, X b ω).PosSemidef := by
    filter_upwards [ae_all_iff.mpr hpos] with ω hω
    exact Matrix.posSemidef_sum Finset.univ fun b _ => hω b
  have hf : ∀ᵐ ω ∂μ, 0 ≤ f ω := hspos.mono fun _ h => (real_matrix_posSemidef_pow h k).trace_nonneg
  have hsub : μ {ω | x ≤ ‖∑ b, X b ω‖} ≤ μ {ω | x ^ k ≤ f ω} := by
    apply measure_mono_ae
    filter_upwards [hspos] with ω hω htail
    exact (pow_le_pow_left₀ hx.le htail k).trans (positive_matrix_norm_pow_le_trace_pow hω hk)
  have hreal : μ.real {ω | x ≤ ‖∑ b, X b ω‖} ≤ μ.real {ω | x ^ k ≤ f ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf hm.1 (x ^ k)
  apply hreal.trans
  apply (le_div_iff₀ (pow_pos hx k)).mpr
  nlinarith only [hmarkov, hm.2]

end
end PoetFormal
