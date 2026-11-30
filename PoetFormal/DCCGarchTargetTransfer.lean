import PoetFormal.DCCShockProductVariance

/-! Transfer the confidence bound for the estimated residual target to
the final joint estimator by isolating its exact coefficient in the
finite-sample GARCH and DCC error bound. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

variable {d p q r k px qx pf qf pe qe : ℕ}

/-- Weight of the target error in the variance-free DCC state. -/
def DCCGarchPath.targetStateWeight (fit : DCCGarchPath d p q) (t : ℕ) : ℝ :=
  (1-fit.a-fit.b) * ∑ s ∈ Finset.range t, fit.b^(t-1-s)

theorem DCCGarchPath.rawBudget_target_split (fit truth : DCCGarchPath d p q) (t : ℕ) (u : ℝ) :
    fit.rawBudget truth t u =
      ({fit with target := truth.target} : DCCGarchPath d p q).rawBudget truth t u +
        fit.targetStateWeight t * ‖fit.target-truth.target‖ := by
  unfold DCCGarchPath.targetStateWeight
  dsimp only [DCCGarchPath.rawBudget,DCCGarchPath.block,dccBlockFromGarch]
  have hSum : (∑ s ∈ Finset.range t, fit.b^(t-1-s) *
        ((1-fit.a-fit.b)*‖fit.target-truth.target‖)) =
      (1-fit.a-fit.b)*(∑ s ∈ Finset.range t, fit.b^(t-1-s))*‖fit.target-truth.target‖ := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [← hSum]
  simp only [sub_self,norm_zero,mul_zero,zero_add,add_mul,mul_add,Finset.sum_add_distrib]
  ring

/-- Coefficient of the target error after normalization and final
marginal standard-deviation scaling in a single block. -/
def DCCGarchPath.targetCovarianceWeight (fit truth : DCCGarchPath d p q) (t : ℕ) (m : ℝ) : ℝ :=
  let dhat := fit.marginal.stdev t
  let d := truth.marginal.stdev t
  ((‖dhat‖/Real.sqrt m)^2 +
    ((‖dhat‖+‖d‖)/Real.sqrt m)*‖rawState truth.block.inputs t‖*
      (‖d‖/(2*(Real.sqrt m)^3))) * fit.targetStateWeight t

theorem DCCGarchPath.errorBudget_target_split (fit truth : DCCGarchPath d p q) (t : ℕ) (u m : ℝ) :
    fit.errorBudget truth t u m =
      ({fit with target := truth.target} : DCCGarchPath d p q).errorBudget truth t u m +
        fit.targetCovarianceWeight truth t m * ‖fit.target-truth.target‖ := by
  dsimp only [DCCGarchPath.errorBudget,DCCGarchPath.targetCovarianceWeight]
  rw [fit.rawBudget_target_split truth t u]
  ring

theorem DCCGarchPath.errorBudget_le_of_target_error (fit truth : DCCGarchPath d p q)
    (t : ℕ) (u m : ℝ) {R : ℝ} (hb : 0 ≤ fit.b) (hWeight : 0 ≤ 1-fit.a-fit.b)
    (hTarget : ‖fit.target-truth.target‖ ≤ R) :
    fit.errorBudget truth t u m ≤
      ({fit with target := truth.target} : DCCGarchPath d p q).errorBudget truth t u m +
        fit.targetCovarianceWeight truth t m * R := by
  rw [fit.errorBudget_target_split truth t u m]
  have hState : 0 ≤ fit.targetStateWeight t :=
    mul_nonneg hWeight (Finset.sum_nonneg fun s _ => pow_nonneg hb _)
  have hCov : 0 ≤ fit.targetCovarianceWeight truth t m := by
    dsimp only [DCCGarchPath.targetCovarianceWeight]
    positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTarget hCov)

/-- Substitute a residual target error radius, such as the confidence
radius of (3.13)–(3.14), in the finite-sample bound for (3.15). The first
two terms keep their separate fitted factor targets. -/
theorem dccEpoetFittedGarch_error_le_of_residual_target
    (Ahat A : Matrix (Fin d) (Fin r) ℝ) (Bhat B : Matrix (Fin d) (Fin k) ℝ)
    (Xhat X : DCCGarchPath r px qx) (Fhat F : DCCGarchPath k pf qf) (Ehat E : DCCGarchPath d pe qe)
    (T t : ℕ) (c rate R : ℝ) {ux uf ue mx mf me : ℝ}
    (hx : DCCGarchControl {Xhat with target := standardizedShockTarget Xhat.marginal T} X t ux mx)
    (hf : DCCGarchControl {Fhat with target := standardizedShockTarget Fhat.marginal T} F t uf mf)
    (he : DCCGarchControl {Ehat with target := standardizedResidualTarget Ehat.marginal T c rate} E t ue me)
    (hTarget : ‖standardizedResidualTarget Ehat.marginal T c rate-E.target‖ ≤ R) :
    ‖dccEpoetFittedGarch Ahat Bhat Xhat Fhat Ehat T t c rate -
        epoetCovariance A B (X.block.covariance t) (F.block.covariance t) (E.block.covariance t)‖ ≤
      (‖Ahat‖^2*({Xhat with target := standardizedShockTarget Xhat.marginal T} :
        DCCGarchPath r px qx).errorBudget X t ux mx +
        (‖Ahat‖+‖A‖)*‖X.block.covariance t‖*‖Ahat-A‖ +
        (‖Bhat‖^2*({Fhat with target := standardizedShockTarget Fhat.marginal T} :
          DCCGarchPath k pf qf).errorBudget F t uf mf +
          (‖Bhat‖+‖B‖)*‖F.block.covariance t‖*‖Bhat-B‖)) +
      (({Ehat with target := E.target} : DCCGarchPath d pe qe).errorBudget E t ue me +
        Ehat.targetCovarianceWeight E t me * R) := by
  have h := dccEpoetFittedGarch_error_le Ahat A Bhat B Xhat X Fhat F Ehat E T t c rate hx hf he
  have hE := DCCGarchPath.errorBudget_le_of_target_error
    ({Ehat with target := standardizedResidualTarget Ehat.marginal T c rate} : DCCGarchPath d pe qe)
    E t ue me he.dcc.persistence_nonneg he.dcc.target_weight_nonneg hTarget
  exact h.trans (add_le_add le_rfl hE)

end
end PoetFormal.DCC
