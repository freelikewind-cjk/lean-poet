import PoetFormal.MatrixMixingTail

/-! # Truncating actual positive matrix blocks

The cutoff is applied to each whole block, so within-block dependence is retained.
The mean of the truncated sum is controlled by the original mean in Loewner order.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

local instance {p : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) := borel _
local instance {p : ℕ} : BorelSpace (Matrix (Fin p) (Fin p) ℝ) := ⟨rfl⟩

theorem positive_matrix_norm_mono {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  have hBbound : B ≤ algebraMap ℝ (Matrix (Fin p) (Fin p) ℝ) ‖B‖ := by
    apply le_algebraMap_of_spectrum_le (ha := (show IsSelfAdjoint B from hB.isHermitian))
    intro x hx
    have hone : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simpa using (pi_norm_const_le (ι := Fin p) (1 : ℝ))
    exact (le_abs_self x).trans ((spectrum.norm_le_norm_mul_of_mem hx).trans
      (by simpa using mul_le_mul_of_nonneg_left hone (norm_nonneg B)))
  have heig := (le_algebraMap_iff_spectrum_le
    (ha := (show IsSelfAdjoint A from hA.isHermitian))).mp (hAB.trans hBbound)
  have hn : ‖A‖ = ‖hA.isHermitian.eigenvalues‖ := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  rw [hn]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact heig _ (hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ Set.mem_range_self i)

def normalizedMatrixCutoff {p : ℕ} (R : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := if ‖A‖ ≤ R then R⁻¹ • A else 0

theorem normalizedMatrixCutoff_measurable {p : ℕ} (R : ℝ) :
    Measurable (normalizedMatrixCutoff (p := p) R) := by
  exact Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    (by fun_prop) measurable_const

theorem normalizedMatrixCutoff_norm_le {p : ℕ} {R : ℝ} (hR : 0 < R)
    (A : Matrix (Fin p) (Fin p) ℝ) : ‖normalizedMatrixCutoff R A‖ ≤ 1 := by
  unfold normalizedMatrixCutoff
  split_ifs with h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    calc R⁻¹ * ‖A‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
         _ = 1 := inv_mul_cancel₀ hR.ne'
  · simp

theorem normalizedMatrixCutoff_posSemidef {p : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    (normalizedMatrixCutoff R A).PosSemidef := by
  unfold normalizedMatrixCutoff
  split_ifs
  · exact hA.smul (inv_nonneg.mpr hR)
  · exact Matrix.PosSemidef.zero

theorem normalizedMatrixCutoff_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    normalizedMatrixCutoff R A ≤ R⁻¹ • A := by
  unfold normalizedMatrixCutoff
  split_ifs
  · exact le_rfl
  · exact (hA.smul (inv_nonneg.mpr hR)).nonneg

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem normalizedMatrixCutoff_mean_bound {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ) {R v : ℝ} (hR : 0 < R)
    (hi : ∀ b, Integrable (X b) μ) (hM : ∀ b, Measurable (X b))
    (hpos : ∀ b, ∀ᵐ ω ∂μ, (X b ω).PosSemidef)
    (hmean : ‖∑ b, ∫ ω, X b ω ∂μ‖ ≤ v) :
    ‖∑ b, ∫ ω, normalizedMatrixCutoff R (X b ω) ∂μ‖ ≤ v / R := by
  have hci b : Integrable (fun ω => normalizedMatrixCutoff R (X b ω)) μ :=
    Integrable.of_bound ((normalizedMatrixCutoff_measurable R).comp (hM b)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω => normalizedMatrixCutoff_norm_le hR (X b ω))
  have hcp b := Matrix.integral_posSemidef_of_ae (hci b)
    ((hpos b).mono fun _ h => normalizedMatrixCutoff_posSemidef hR.le h)
  have hp b := Matrix.integral_posSemidef_of_ae (hi b) (hpos b)
  have hle : (∑ b, ∫ ω, normalizedMatrixCutoff R (X b ω) ∂μ) ≤
      R⁻¹ • ∑ b, ∫ ω, X b ω ∂μ := by
    rw [Finset.smul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [← integral_smul]
    exact RMT.integral_matrix_le_of_ae_le (hci b) ((hi b).smul R⁻¹)
      ((hpos b).mono fun _ h => normalizedMatrixCutoff_le hR.le h)
  have hn := positive_matrix_norm_mono (Matrix.posSemidef_sum Finset.univ fun b _ => hcp b)
    ((Matrix.posSemidef_sum Finset.univ fun b _ => hp b).smul (inv_nonneg.mpr hR.le)) hle
  apply hn.trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm v]
  exact mul_le_mul_of_nonneg_left hmean (inv_nonneg.mpr hR.le)

theorem matrix_sum_tail_cutoff {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ) {R x : ℝ} (hR : 0 < R) :
    μ.real {ω | R * x ≤ ‖∑ b, X b ω‖} ≤
      μ.real {ω | ∃ b, R < ‖X b ω‖} +
      μ.real {ω | x ≤ ‖∑ b, normalizedMatrixCutoff R (X b ω)‖} := by
  apply (measureReal_mono (μ := μ) (s₂ :=
    {ω | ∃ b, R < ‖X b ω‖} ∪ {ω | x ≤ ‖∑ b, normalizedMatrixCutoff R (X b ω)‖}) ?_).trans
      (measureReal_union_le _ _)
  intro ω hω
  by_cases hbad : ∃ b, R < ‖X b ω‖
  · exact Or.inl hbad
  · right
    have hg (b : Fin N) : ‖X b ω‖ ≤ R := le_of_not_gt fun hb => hbad ⟨b,hb⟩
    simp only [Set.mem_ofPred_eq, normalizedMatrixCutoff, hg, ↓reduceIte,
      ← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    have hh : R * x ≤ ‖∑ b, X b ω‖ := hω
    calc x = R⁻¹ * (R * x) := by rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR.le)

theorem positive_matrix_mixing_tail_with_cutoff {p N : ℕ}
    (X : Fin N → Ω → Matrix (Fin p) (Fin p) ℝ)
    (m₁ m₂ : ℕ → MeasurableSpace Ω)
    (h₁ : ∀ i, m₁ i ≤ ‹MeasurableSpace Ω›) (h₂ : ∀ i, m₂ i ≤ ‹MeasurableSpace Ω›)
    (hP : ∀ i (b : Fin N), b.val < i → Measurable[m₁ i] (X b))
    (hF : ∀ b : Fin N, Measurable[m₂ b.val] (X b))
    (hi : ∀ b, Integrable (X b) μ)
    (hpos : ∀ b, ∀ᵐ ω ∂μ, (X b ω).PosSemidef)
    {R v α l x : ℝ} (hR : 0 < R) (hmean : ‖∑ b, ∫ ω, X b ω ∂μ‖ ≤ v)
    (hα : 0 ≤ α) (hmix : ∀ i, Mixing.alphaMixCoeff μ (m₁ i) (m₂ i) ≤ α)
    (hl : 0 < l) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | R * x ≤ ‖∑ b, X b ω‖} ≤ μ.real {ω | ∃ b, R < ‖X b ω‖} +
      (((k.factorial : ℝ) / l ^ k) * p * Real.exp ((Real.exp l - 1) * (v / R)) +
        4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * α) / x ^ k := by
  let Y := fun b ω => normalizedMatrixCutoff R (X b ω)
  have hM b : Measurable (X b) := (hF b).mono (h₂ b.val) le_rfl
  have hYP i b hb : Measurable[m₁ i] (Y b) :=
    (normalizedMatrixCutoff_measurable R).comp (hP i b hb)
  have hYF b : Measurable[m₂ b.val] (Y b) :=
    (normalizedMatrixCutoff_measurable R).comp (hF b)
  have hYpos b : ∀ᵐ ω ∂μ, (Y b ω).PosSemidef :=
    (hpos b).mono fun _ h => normalizedMatrixCutoff_posSemidef hR.le h
  have hYn b : ∀ᵐ ω ∂μ, ‖Y b ω‖ ≤ 1 :=
    Filter.Eventually.of_forall fun ω => normalizedMatrixCutoff_norm_le hR (X b ω)
  have hYm : ‖∑ b, ∫ ω, Y b ω ∂μ‖ ≤ v / R :=
    normalizedMatrixCutoff_mean_bound X hR hi hM hpos hmean
  exact (matrix_sum_tail_cutoff X hR).trans (add_le_add le_rfl
    (positive_matrix_mixing_norm_tail Y m₁ m₂ h₁ h₂ hYP hYF hYpos hYn hYm hα hmix hl hx hk))

end Probability
end
end PoetFormal
