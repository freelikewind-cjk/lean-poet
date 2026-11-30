import PoetFormal.DCCGarchInputs
import PoetFormal.FixedExposurePortfolio

/-! Minimum-variance portfolio risk for the three-block forecast in equation (3.15). -/

open scoped Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

/-- The three GARCH forecasts and the two estimated loading matrices may all
contribute to the error. At a fixed evaluation date their combined bound controls
the true excess variance of the portfolio chosen with the fitted covariance.
For a one-step forecast from a sample of size `T`, use `t = T + 1`. -/
theorem dccEpoetFittedGarch_portfolio_relative_variance
    {d r k px qx pf qf pe qe : ℕ}
    (Ahat A : Matrix (Fin d) (Fin r) ℝ) (Bhat B : Matrix (Fin d) (Fin k) ℝ)
    (Xhat X : DCCGarchPath r px qx) (Fhat F : DCCGarchPath k pf qf)
    (Ehat E : DCCGarchPath d pe qe) (T t : ℕ) (c rate : ℝ)
    {ux uf ue mx mf me κ ε : ℝ}
    (hx : DCCGarchControl {Xhat with target := standardizedShockTarget Xhat.marginal T} X t ux mx)
    (hf : DCCGarchControl {Fhat with target := standardizedShockTarget Fhat.marginal T} F t uf mf)
    (he : DCCGarchControl {Ehat with target := standardizedResidualTarget Ehat.marginal T c rate} E t ue me)
    (hbudget :
      ‖Ahat‖^2 * ({Xhat with target := standardizedShockTarget Xhat.marginal T} :
        DCCGarchPath r px qx).errorBudget X t ux mx +
      (‖Ahat‖ + ‖A‖) * ‖X.block.covariance t‖ * ‖Ahat - A‖ +
      (‖Bhat‖^2 * ({Fhat with target := standardizedShockTarget Fhat.marginal T} :
        DCCGarchPath k pf qf).errorBudget F t uf mf +
        (‖Bhat‖ + ‖B‖) * ‖F.block.covariance t‖ * ‖Bhat - B‖) +
      ({Ehat with target := standardizedResidualTarget Ehat.marginal T c rate} :
        DCCGarchPath d pe qe).errorBudget E t ue me ≤ ε)
    (hκ : 0 < κ) (hsmall : ε < κ)
    {feasible : Set (EuclideanSpace ℝ (Fin d))} (hconvex : Convex ℝ feasible)
    {oracle chosen : EuclideanSpace ℝ (Fin d)} (horacle : oracle ∈ feasible)
    (hchosen : chosen ∈ feasible) :
    let truth := epoetCovariance A B (X.block.covariance t) (F.block.covariance t) (E.block.covariance t)
    let forecast := dccEpoetFittedGarch Ahat Bhat Xhat Fhat Ehat T t c rate
    truth.IsHermitian → forecast.IsHermitian → Coercive truth κ →
    (∀ w ∈ feasible, quadraticRisk truth oracle ≤ quadraticRisk truth w) →
    (∀ w ∈ feasible, quadraticRisk forecast chosen ≤ quadraticRisk forecast w) →
    0 ≤ quadraticRisk truth chosen - quadraticRisk truth oracle ∧
      quadraticRisk truth chosen - quadraticRisk truth oracle ≤
        (ε^2 / (κ^2 - ε^2)) * quadraticRisk truth oracle := by
  dsimp only
  intro htruth hforecast hfloor horacleMin hchosenMin
  have herror := (dccEpoetFittedGarch_error_le Ahat A Bhat B Xhat X Fhat F Ehat E
    T t c rate hx hf he).trans hbudget
  obtain ⟨hzero, hscaled⟩ := constrainedQuadratic_relative_regret htruth hforecast
    hκ hfloor herror hconvex horacle hchosen horacleMin hchosenMin
  have hε : 0 ≤ ε := (norm_nonneg _).trans herror
  have hden : 0 < κ^2 - ε^2 := sub_pos.mpr (pow_lt_pow_left₀ hsmall hε (by decide))
  refine ⟨hzero, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  simpa only [mul_comm (κ^2 - ε^2)] using hscaled

end PoetFormal.DCC
