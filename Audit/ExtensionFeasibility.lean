import PoetFormal.BickelLevina
import PoetFormal.Inverse

/-! Feasibility probes, not claims of mathematical or formalization novelty.
These deterministic lemmas do not formalize the proposed noisy-data statistical theorem.
-/
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal.Feasibility

noncomputable def quadraticRisk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, matrixOperator A x⟫

theorem quadratic_risk_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {ε : ℝ} (he : ‖B - A‖ ≤ ε)
    (x : EuclideanSpace ℝ ι) :
    |quadraticRisk B x - quadraticRisk A x| ≤ ε * ‖x‖ ^ 2 := by
  have hnorm : ‖matrixOperator (B - A) x‖ ≤ ε * ‖x‖ :=
    ((matrixOperator (B - A)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by simpa only [matrixOperator, ← Matrix.cstar_norm_def]
        using he) (norm_nonneg x))
  have hlin : matrixOperator (B - A) x = matrixOperator B x - matrixOperator A x := by
    simp only [matrixOperator, map_sub, sub_apply]
  calc
    _ = |⟪x, matrixOperator (B - A) x⟫| := by
      rw [hlin, inner_sub_right]; rfl
    _ ≤ ‖x‖ * ‖matrixOperator (B - A) x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (ε * ‖x‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg x)
    _ = _ := by ring

theorem approximate_minimizer_excess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {ε R τ : ℝ} {xhat xstar : EuclideanSpace ℝ ι}
    (he : ‖B - A‖ ≤ ε) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hhat : ‖xhat‖ ≤ R) (hstar : ‖xstar‖ ≤ R)
    (hopt : quadraticRisk B xhat ≤ quadraticRisk B xstar + τ)
    (htrue : quadraticRisk A xstar ≤ quadraticRisk A xhat) :
    0 ≤ quadraticRisk A xhat - quadraticRisk A xstar ∧
      quadraticRisk A xhat - quadraticRisk A xstar ≤ 2 * R ^ 2 * ε + τ := by
  have hh := abs_le.mp (quadratic_risk_error he xhat)
  have hs := abs_le.mp (quadratic_risk_error he xstar)
  have hhatSq : ‖xhat‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg xhat]
  have hstarSq : ‖xstar‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg xstar]
  have hhatE := mul_le_mul_of_nonneg_left hhatSq hε
  have hstarE := mul_le_mul_of_nonneg_left hstarSq hε
  constructor <;> nlinarith

end PoetFormal.Feasibility

#print axioms PoetFormal.Feasibility.quadratic_risk_error
#print axioms PoetFormal.Feasibility.approximate_minimizer_excess
