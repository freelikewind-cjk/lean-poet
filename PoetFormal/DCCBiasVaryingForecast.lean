import PoetFormal.DCCBiasIdentifiableGarch
import PoetFormal.DCCBiasTerminalForecast

/-! Applying the fitted DCC residual block to the varying, identifiable
GARCH example preserves the fixed-time prediction lower bound. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

private def varyingScale (t : ℤ) (ω : SeedPath 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (biasVaryingVariance t ω i))

private theorem varyingScale_opNorm_ge (t : ℤ) (ω : SeedPath 3) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (1/2 : ℝ)*‖A‖ ≤ ‖varyingScale t ω*A*varyingScale t ω‖ := by
  let d (i : Fin 2) := Real.sqrt (biasVaryingVariance t ω i)
  let D := varyingScale t ω
  let R := Matrix.diagonal (fun i => (d i)⁻¹)
  let U := D*A*D
  let c := Real.sqrt (2 : ℝ)
  have hD (i : Fin 2) : 0 < d i :=
    Real.sqrt_pos.2 ((by norm_num : (0 : ℝ) < 1/2).trans_le (biasVaryingVariance_bounds t ω i).1)
  have hDinv (i : Fin 2) : (d i)⁻¹ ≤ c := by
    rw [show (d i)⁻¹ = Real.sqrt (biasVaryingVariance t ω i)⁻¹ from (Real.sqrt_inv _).symm]
    apply Real.sqrt_le_sqrt
    exact ((inv_le_inv₀ ((by norm_num : (0 : ℝ) < 1/2).trans_le
      (biasVaryingVariance_bounds t ω i).1) (by norm_num : (0 : ℝ) < 1/2)).2
      (biasVaryingVariance_bounds t ω i).1).trans_eq (by norm_num)
  have hNorm : ‖R‖ ≤ c := by
    rw [show R = Matrix.diagonal (fun i => (d i)⁻¹) from rfl,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    simpa only [Real.norm_eq_abs,abs_of_pos (inv_pos.2 (hD i))] using hDinv i
  have hRD : R*D = 1 := by
    change Matrix.diagonal (fun i => (d i)⁻¹)*Matrix.diagonal d = 1
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hD i).ne'
  have hDR : D*R = 1 := by
    change Matrix.diagonal d*Matrix.diagonal (fun i => (d i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hD i).ne'
  have hId : R*U*R = A := by
    calc
      _ = (R*D)*A*(D*R) := by simp only [U,Matrix.mul_assoc]
      _ = _ := by rw [hRD,hDR,Matrix.one_mul,Matrix.mul_one]
  have hc : c^2 = 2 := Real.sq_sqrt (by norm_num)
  have h : ‖A‖ ≤ 2*‖U‖ := calc
    _ = ‖R*U*R‖ := by rw [hId]
    _ ≤ ‖R‖*‖U‖*‖R‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ c*‖U‖*c := by gcongr
    _ = _ := by rw [← hc]; ring
  change (1/2 : ℝ)*‖A‖ ≤ ‖U‖
  linarith only [h]

private theorem conditionalCovariance_varyingScale (t : ℤ) (ω : SeedPath 3) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    conditionalCovariance (fun i => Real.sqrt (biasVaryingVariance t ω i)) Q =
      varyingScale t ω*conditionalCovariance (fun _ => 1) Q*varyingScale t ω := by
  ext i j
  simp only [conditionalCovariance,diagonalScale,varyingScale,Matrix.diagonal_mul,Matrix.mul_diagonal,
    div_eq_mul_inv,one_mul]
  ring

def biasVaryingRefittedBlock (n : ℕ) (ω : SeedPath 3) (a b c rate : ℝ)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) : DCCVolatilityBlock 2 :=
  dccBlockFromGarch (biasVaryingGarchInput ω) a b
    (standardizedResidualTarget (biasVaryingGarchInput ω) n c rate) initial

private theorem biasVaryingRefittedBlock_inputs_eq (n : ℕ) (ω : SeedPath 3) (a b c rate : ℝ)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) :
    (biasVaryingRefittedBlock n ω a b c rate initial).inputs =
      (biasRefittedResidualBlock n ω a b c rate initial).inputs := by
  simp only [biasVaryingRefittedBlock,biasRefittedResidualBlock,biasVaryingGarchInput_target_eq,dccBlockFromGarch,
    biasVaryingGarchInput_standardized,biasGarchInput_standardized]

theorem biasVaryingTerminalRefitError_ge (n : ℕ) (ω : SeedPath 3) (a b c rate : ℝ)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) :
    (1/2 : ℝ)*biasTerminalRefitError n ω a b c rate initial ≤
      ‖(biasVaryingRefittedBlock n ω a b c rate initial).covariance (n+1)-biasVaryingCovariance (↑(n+1) : ℤ) ω‖ := by
  let t := n+1
  let fit := biasRefittedResidualBlock n ω a b c rate initial
  let fit' := biasVaryingRefittedBlock n ω a b c rate initial
  let D := varyingScale (t : ℤ) ω
  have hFit : fit'.covariance t = D*fit.covariance t*D := by
    have hEq := biasVaryingRefittedBlock_inputs_eq n ω a b c rate initial
    change fit'.inputs = fit.inputs at hEq
    change conditionalCovariance (fun i => Real.sqrt (biasVaryingVariance (t : ℤ) ω i))
      (rawState fit'.inputs t) = _
    rw [hEq,conditionalCovariance_varyingScale]
    change D*conditionalCovariance (fun _ => 1) (rawState fit.inputs t)*D = _
    rw [show fit.covariance t = _ from biasRefittedResidualBlock_covariance n ω a b c rate initial t]
  have hTruth : biasVaryingCovariance (t : ℤ) ω = D*biasTrueCovariance (t : ℤ) ω*D :=
    conditionalCovariance_varyingScale _ _ _
  change (1/2 : ℝ)*‖fit.covariance t-biasTrueCovariance (t : ℤ) ω‖ ≤
    ‖fit'.covariance t-biasVaryingCovariance (t : ℤ) ω‖
  rw [hFit,hTruth,← Matrix.sub_mul,← Matrix.mul_sub]
  exact varyingScale_opNorm_ge _ _ _

set_option maxHeartbeats 500000 in
/-- The lower probability bound applies at exactly T+1 with positive and
identifiable ARCH and GARCH coefficients and a nonconstant variance. -/
theorem biasVaryingTerminal_risk_eventually_positive
    (a b C : ℕ → SeedPath 3 → ℝ) (initial : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax reference : ℝ} (hB₀ : 0 ≤ B) (hB₁ : B < 1)
    (href₀ : 0 ≤ reference) (href₁ : reference ≤ 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3)
    (hWeight : TendstoInMeasure biasPathLaw (fun n ω => a n ω/(1-b n ω)) atTop (fun _ => reference)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c ≤ biasPathLaw.real {ω | (1/8000 : ℝ) ≤
        ‖(biasVaryingRefittedBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1) -
          biasVaryingCovariance (↑(n+1) : ℤ) ω‖} := by
  obtain ⟨c,hc,h⟩ := biasDccRefit_terminal_risk_eventually_positive a b C initial rate hB₀ hB₁
    href₀ href₁ hr hRate hC hFit hWeight
  refine ⟨c,hc,h.mono fun n hn => hn.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  intro ω hω
  have hV := biasVaryingTerminalRefitError_ge n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)
  refine (show (1/8000 : ℝ) = (1/2)*(1/4000) by norm_num).le.trans ?_
  exact (mul_le_mul_of_nonneg_left hω (by norm_num : (0 : ℝ) ≤ 1/2)).trans hV

end
end PoetFormal.DCC
