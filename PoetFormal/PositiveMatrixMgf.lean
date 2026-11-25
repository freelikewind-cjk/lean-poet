import StatsMLlib.Probability.RandomMatrix.Bernstein

/-! # Exponential bounds for bounded positive matrices

The independent-copy estimate needed for a later finite-moment comparison.
Independence here is explicit; this module does not apply it to dependent time blocks.
-/
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

theorem exp_le_secant {x R l : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hxR : x ≤ R) :
    Real.exp (l * x) ≤ 1 + ((Real.exp (l * R) - 1) / R) * x := by
  have ht : x / R ≤ 1 := (div_le_one hR).mpr hxR
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (l * R))
    (show 0 ≤ 1 - x / R by linarith) (div_nonneg hx hR.le)
    (show (1 - x / R) + x / R = 1 by ring)
  have he : (1 - x / R) • (0 : ℝ) + (x / R) • (l * R) = l * x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp
  rw [he] at h
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at h
  exact h.trans_eq (show (1 - x / R) + x / R * Real.exp (l * R) =
      1 + ((Real.exp (l * R) - 1) / R) * x by ring)

theorem positive_matrix_exp_le_secant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {R l : ℝ} (hA : A.PosSemidef) (hR : 0 < R) (hnorm : ‖A‖ ≤ R) :
    NormedSpace.exp (l • A) ≤ 1 + ((Real.exp (l * R) - 1) / R) • A := by
  let q := (Real.exp (l * R) - 1) / R
  have hc : cfc (fun x : ℝ => Real.exp (l * x)) A ≤ cfc (fun x : ℝ => 1 + q * x) A := by
    refine (cfc_le_iff _ _ A (ha := (show IsSelfAdjoint A from hA.isHermitian))
      (hf := by fun_prop) (hg := by fun_prop)).mpr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
    have hone : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simpa using (pi_norm_const_le (ι := Fin n) (1 : ℝ))
    have hxR : x ≤ R := calc
      x ≤ ‖x‖ := le_abs_self x
      _ ≤ ‖A‖ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := spectrum.norm_le_norm_mul_of_mem hx
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg A)
      _ ≤ R := by simpa using hnorm
    exact exp_le_secant hR hx0 hxR
  have hleft : cfc (fun x : ℝ => Real.exp (l * x)) A = NormedSpace.exp (l • A) := by
    rw [cfc_comp_const_mul (r := l) (f := Real.exp) (a := A)
      (ha := (show IsSelfAdjoint A from hA.isHermitian))]
    exact CFC.real_exp_eq_normedSpace_exp (a := l • A)
      (ha := hA.isHermitian.smul (by rw [isSelfAdjoint_iff]; simp))
  have hright : cfc (fun x : ℝ => 1 + q * x) A = 1 + q • A := by
    rw [cfc_const_add (1 : ℝ) (fun x : ℝ => q * x) A
      (ha := (show IsSelfAdjoint A from hA.isHermitian))]
    rw [cfc_const_mul_id (r := q) (a := A)
      (ha := (show IsSelfAdjoint A from hA.isHermitian))]
    simp
  simpa only [hleft, hright] using hc

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem positive_matrix_individual_mgf {n : ℕ} (X : Ω → Matrix (Fin n) (Fin n) ℝ)
    {R l : ℝ} (hR : 0 < R) (hl : 0 ≤ l) (hi : Integrable X μ)
    (hpos : ∀ᵐ ω ∂μ, (X ω).PosSemidef) (hnorm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ R) :
    (∫ ω, NormedSpace.exp (l • X ω) ∂μ) ≤
      NormedSpace.exp (((Real.exp (l * R) - 1) / R) • ∫ ω, X ω ∂μ) := by
  let q := (Real.exp (l * R) - 1) / R
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl hR.le))) hR.le
  have hexp : Integrable (fun ω => NormedSpace.exp (l • X ω)) μ :=
    RMT.matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound
      (X := fun _ : Fin 1 => X) (K := R) (l := l) 0 hi hnorm
  have henv : (∫ ω, NormedSpace.exp (l • X ω) ∂μ) ≤
      ∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) + q • X ω ∂μ := by
    apply RMT.integral_matrix_le_of_ae_le hexp ((integrable_const _).add (hi.smul q))
    filter_upwards [hpos,hnorm] with ω hp hn
    exact positive_matrix_exp_le_secant hp hR hn
  have he : (∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) + q • X ω ∂μ) =
      1 + q • ∫ ω, X ω ∂μ := by
    have hiq : Integrable (fun ω => q • X ω) μ := hi.smul q
    rw [integral_add (integrable_const _) hiq, integral_const, integral_smul]
    simp
  exact (henv.trans_eq he).trans
    (RMT.one_add_smul_le_exp_smul_of_posSemidef (Matrix.integral_posSemidef_of_ae hi hpos) hq)

end Probability
end
end PoetFormal
