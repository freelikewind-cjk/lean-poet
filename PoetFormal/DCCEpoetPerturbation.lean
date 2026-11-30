import PoetFormal.DCCRawPerturbation
import PoetFormal.PrecisionPerturbation
import PoetFormal.MatrixMixingMoments
import PoetFormal.SelectedThresholdedCovariance

/-! Operator-norm perturbation for the original diagonally normalized DCC
covariance and the three-block aggregation in equation (3.15). -/

open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

variable {p k r : ℕ}

def diagonalScale (d : Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun i => d i / Real.sqrt (Q i i))

/-- Equations (2.6) and (2.7) combine diagonal correlation normalization
and diagonal marginal standard deviations in a single congruence. -/
def conditionalCovariance (d : Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  diagonalScale d Q * Q * diagonalScale d Q

theorem sqrt_inv_sub_abs_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x-y| / (2*(Real.sqrt m)^3) := by
  have hm' := Real.sqrt_pos.2 hm
  have hx' := Real.sqrt_pos.2 (hm.trans_le hx)
  have hy' := Real.sqrt_pos.2 (hm.trans_le hy)
  let z := Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)
  have hz : 0 < z := by positivity
  have hfrac : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ = (y-x)/z := by
    apply (eq_div_iff hz.ne').2
    calc
      _ = (Real.sqrt y-Real.sqrt x)*(Real.sqrt x+Real.sqrt y) := by
        dsimp [z]
        field_simp
      _ = y-x := by nlinarith only [Real.sq_sqrt (hm.trans_le hx).le,Real.sq_sqrt (hm.trans_le hy).le]
  have hx₀ := Real.sqrt_le_sqrt hx
  have hy₀ := Real.sqrt_le_sqrt hy
  have hden : 2*(Real.sqrt m)^3 ≤ z := by
    calc
      _ = (Real.sqrt m * Real.sqrt m) * (Real.sqrt m + Real.sqrt m) := by ring
      _ ≤ z := by dsimp [z]; gcongr
  rw [hfrac,abs_div,abs_of_pos hz,abs_sub_comm y x]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

theorem diagonalScale_opNorm_le (d : Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    {m : ℝ} (hm : 0 < m) (hQ : ∀ i, m ≤ Q i i) :
    ‖diagonalScale d Q‖ ≤ ‖d‖ / Real.sqrt m := by
  rw [diagonalScale, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖d‖ / Real.sqrt m)).2
  intro i
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.sqrt_pos.2 (hm.trans_le (hQ i)))]
  have hd := norm_le_pi_norm d i
  rw [Real.norm_eq_abs] at hd
  exact (div_le_div_of_nonneg_right hd (Real.sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.2 hm) (Real.sqrt_le_sqrt (hQ i)))

/-- The diagonal lower bound is the only condition on the two raw matrices.
In particular the estimate need not be positive semidefinite. -/
theorem diagonalScale_error_le (dhat d : Fin p → ℝ) (Qhat Q : Matrix (Fin p) (Fin p) ℝ)
    {m : ℝ} (hm : 0 < m) (hhat : ∀ i, m ≤ Qhat i i) (hQ : ∀ i, m ≤ Q i i) :
    ‖diagonalScale dhat Qhat - diagonalScale d Q‖ ≤
      ‖dhat-d‖ / Real.sqrt m + ‖d‖ * ‖Qhat-Q‖ / (2*(Real.sqrt m)^3) := by
  rw [diagonalScale,diagonalScale,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let x := Qhat i i
  let y := Q i i
  have hx := Real.sqrt_pos.2 (hm.trans_le (hhat i))
  have hd := norm_le_pi_norm (dhat-d) i
  rw [Real.norm_eq_abs,Pi.sub_apply] at hd
  have hy := norm_le_pi_norm d i
  rw [Real.norm_eq_abs] at hy
  have hentry : |x-y| ≤ ‖Qhat-Q‖ := matrix_entry_abs_le_operator_norm (Qhat-Q) i i
  have hInv := sqrt_inv_sub_abs_le hm (hhat i) (hQ i)
  change |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x-y| / (2*(Real.sqrt m)^3) at hInv
  change ‖dhat i / Real.sqrt x - d i / Real.sqrt y‖ ≤ _
  rw [Real.norm_eq_abs,show dhat i / Real.sqrt x - d i / Real.sqrt y =
    (dhat i-d i) / Real.sqrt x + d i * ((Real.sqrt x)⁻¹-(Real.sqrt y)⁻¹) by
      simp only [div_eq_mul_inv]
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hx,abs_mul]
  have hFirst : |dhat i-d i| / Real.sqrt x ≤ ‖dhat-d‖ / Real.sqrt m :=
    (div_le_div_of_nonneg_right hd hx.le).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.2 hm) (Real.sqrt_le_sqrt (hhat i)))
  have hSecond : |d i| * |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤
      ‖d‖ * ‖Qhat-Q‖ / (2*(Real.sqrt m)^3) := by
    rw [mul_div_assoc]
    exact mul_le_mul hy (hInv.trans (div_le_div_of_nonneg_right hentry (by positivity)))
      (abs_nonneg _) (norm_nonneg _)
  exact add_le_add hFirst hSecond

private theorem loadingCovariance_error_le (Lhat L : Matrix (Fin p) (Fin k) ℝ)
    (Chat C : Matrix (Fin k) (Fin k) ℝ) :
    ‖Lhat*Chat*Lhatᵀ - L*C*Lᵀ‖ ≤
      ‖Lhat‖^2 * ‖Chat-C‖ + (‖Lhat‖+‖L‖) * ‖C‖ * ‖Lhat-L‖ := by
  have h : Lhat*Chat*Lhatᵀ - L*C*Lᵀ =
      Lhat*(Chat-C)*Lhatᵀ + (Lhat-L)*C*Lhatᵀ + L*C*(Lhat-L)ᵀ := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h]
  have hA := matrix_opNorm_mul_three Lhat (Chat-C) Lhatᵀ
  have hB := matrix_opNorm_mul_three (Lhat-L) C Lhatᵀ
  have hC := matrix_opNorm_mul_three L C (Lhat-L)ᵀ
  rw [real_opNorm_transpose] at hA hB hC
  calc
    _ ≤ (‖Lhat‖*‖Chat-C‖*‖Lhat‖ + ‖Lhat-L‖*‖C‖*‖Lhat‖) + ‖L‖*‖C‖*‖Lhat-L‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC)
    _ = _ := by ring

/-- Fully propagated finite-sample error from a raw-state bound and a
marginal standard-deviation error. The loading of the diagonal error is
proportional to the raw matrix's operator norm. -/
theorem conditionalCovariance_error_le (dhat d : Fin p → ℝ) (Qhat Q : Matrix (Fin p) (Fin p) ℝ)
    {m qError : ℝ} (hm : 0 < m) (hhat : ∀ i, m ≤ Qhat i i) (hQ : ∀ i, m ≤ Q i i)
    (hError : ‖Qhat-Q‖ ≤ qError) :
    ‖conditionalCovariance dhat Qhat-conditionalCovariance d Q‖ ≤
      (‖dhat‖/Real.sqrt m)^2*qError +
        ((‖dhat‖+‖d‖)/Real.sqrt m)*‖Q‖*
          (‖dhat-d‖/Real.sqrt m + ‖d‖*qError/(2*(Real.sqrt m)^3)) := by
  let W := diagonalScale d Q
  let What := diagonalScale dhat Qhat
  have hW : Wᵀ = W := Matrix.diagonal_transpose _
  have hWhat : Whatᵀ = What := Matrix.diagonal_transpose _
  have h := loadingCovariance_error_le What W Qhat Q
  rw [hW,hWhat] at h
  have hM := diagonalScale_opNorm_le d Q hm hQ
  have hMhat := diagonalScale_opNorm_le dhat Qhat hm hhat
  have hD := diagonalScale_error_le dhat d Qhat Q hm hhat hQ
  have hq := (norm_nonneg _).trans hError
  have hScaleError : ‖diagonalScale dhat Qhat-diagonalScale d Q‖ ≤
      ‖dhat-d‖/Real.sqrt m + ‖d‖*qError/(2*(Real.sqrt m)^3) := hD.trans (by gcongr)
  change ‖What*Qhat*What-W*Q*W‖ ≤ _
  refine h.trans ?_
  calc
    _ ≤ (‖dhat‖/Real.sqrt m)^2*qError +
        (‖dhat‖/Real.sqrt m+‖d‖/Real.sqrt m)*‖Q‖*
          (‖dhat-d‖/Real.sqrt m + ‖d‖*qError/(2*(Real.sqrt m)^3)) := by
      dsimp only [W,What]
      gcongr
    _ = _ := by rw [add_div]

/-- The deterministic bound for one fitted DCC-GARCH block at time t. -/
def conditionalErrorBudget (fit truth : DCCInputs p) (dhat d : Fin p → ℝ) (t : ℕ) (m : ℝ) : ℝ :=
  let E := rawErrorBudget fit truth t
  (‖dhat‖/Real.sqrt m)^2*E +
    ((‖dhat‖+‖d‖)/Real.sqrt m)*‖rawState truth t‖*
      (‖dhat-d‖/Real.sqrt m + ‖d‖*E/(2*(Real.sqrt m)^3))

theorem conditionalCovariance_error_le_budget (fit truth : DCCInputs p) (dhat d : Fin p → ℝ) (t : ℕ)
    {m : ℝ} (hm : 0 < m) (hhat : ∀ i, m ≤ rawState fit t i i) (hQ : ∀ i, m ≤ rawState truth t i i)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (ht : 0 ≤ 1-fit.a-fit.b) :
    ‖conditionalCovariance dhat (rawState fit t)-conditionalCovariance d (rawState truth t)‖ ≤
      conditionalErrorBudget fit truth dhat d t m :=
  conditionalCovariance_error_le _ _ _ _ hm hhat hQ (rawState_error_le fit truth t ha hb ht)

def epoetCovariance (A : Matrix (Fin p) (Fin r) ℝ) (B : Matrix (Fin p) (Fin k) ℝ)
    (X : Matrix (Fin r) (Fin r) ℝ) (F : Matrix (Fin k) (Fin k) ℝ) (E : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  A*X*Aᵀ+B*F*Bᵀ+E

/-- Spectral-norm transfer for equation (3.15). The three covariance error
budgets can use different diagonal floors and different recursion parameters. -/
theorem epoetCovariance_error_le (Ahat A : Matrix (Fin p) (Fin r) ℝ) (Bhat B : Matrix (Fin p) (Fin k) ℝ)
    (Xhat X : Matrix (Fin r) (Fin r) ℝ) (Fhat F : Matrix (Fin k) (Fin k) ℝ)
    (Ehat E : Matrix (Fin p) (Fin p) ℝ) {ex ef ee : ℝ}
    (hx : ‖Xhat-X‖ ≤ ex) (hf : ‖Fhat-F‖ ≤ ef) (he : ‖Ehat-E‖ ≤ ee) :
    ‖epoetCovariance Ahat Bhat Xhat Fhat Ehat-epoetCovariance A B X F E‖ ≤
      ‖Ahat‖^2*ex + (‖Ahat‖+‖A‖)*‖X‖*‖Ahat-A‖ +
      (‖Bhat‖^2*ef + (‖Bhat‖+‖B‖)*‖F‖*‖Bhat-B‖) + ee := by
  have hx' := loadingCovariance_error_le Ahat A Xhat X
  have hf' := loadingCovariance_error_le Bhat B Fhat F
  have hEq : epoetCovariance Ahat Bhat Xhat Fhat Ehat-epoetCovariance A B X F E =
      (Ahat*Xhat*Ahatᵀ-A*X*Aᵀ)+(Bhat*Fhat*Bhatᵀ-B*F*Bᵀ)+(Ehat-E) := by
    unfold epoetCovariance
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx' hf')) he) |>.trans ?_
  gcongr

structure DCCVolatilityBlock (p : ℕ) where
  inputs : DCCInputs p
  stdev : ℕ → Fin p → ℝ

def DCCVolatilityBlock.covariance (block : DCCVolatilityBlock p) (t : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  conditionalCovariance (block.stdev t) (rawState block.inputs t)

/-- Conditions at the evaluated time and the fitted coefficients' simplex
constraints. Each block can use its own lower bound. -/
structure DCCBlockControl (fit truth : DCCVolatilityBlock p) (t : ℕ) (m : ℝ) : Prop where
  floor_pos : 0 < m
  fit_diagonal : ∀ i, m ≤ rawState fit.inputs t i i
  true_diagonal : ∀ i, m ≤ rawState truth.inputs t i i
  shock_weight_nonneg : 0 ≤ fit.inputs.a
  persistence_nonneg : 0 ≤ fit.inputs.b
  target_weight_nonneg : 0 ≤ 1-fit.inputs.a-fit.inputs.b

def DCCVolatilityBlock.errorBudget (fit truth : DCCVolatilityBlock p) (t : ℕ) (m : ℝ) : ℝ :=
  conditionalErrorBudget fit.inputs truth.inputs (fit.stdev t) (truth.stdev t) t m

private theorem DCCVolatilityBlock.covariance_error_le
    (fit truth : DCCVolatilityBlock p) (t : ℕ) {m : ℝ} (h : DCCBlockControl fit truth t m) :
    ‖fit.covariance t-truth.covariance t‖ ≤ fit.errorBudget truth t m :=
  conditionalCovariance_error_le_budget _ _ _ _ _ h.floor_pos h.fit_diagonal h.true_diagonal
    h.shock_weight_nonneg h.persistence_nonneg h.target_weight_nonneg

/-- Joint bound for the covariance formula in (3.15), using (2.6) and (2.7)
for the two factor blocks and the residual block. -/
theorem dccEpoet_joint_error_le (Ahat A : Matrix (Fin p) (Fin r) ℝ) (Bhat B : Matrix (Fin p) (Fin k) ℝ)
    (Xhat X : DCCVolatilityBlock r) (Fhat F : DCCVolatilityBlock k) (Ehat E : DCCVolatilityBlock p)
    (t : ℕ) {mx mf me : ℝ}
    (hx : DCCBlockControl Xhat X t mx) (hf : DCCBlockControl Fhat F t mf) (he : DCCBlockControl Ehat E t me) :
    ‖epoetCovariance Ahat Bhat (Xhat.covariance t) (Fhat.covariance t) (Ehat.covariance t) -
        epoetCovariance A B (X.covariance t) (F.covariance t) (E.covariance t)‖ ≤
      ‖Ahat‖^2*Xhat.errorBudget X t mx + (‖Ahat‖+‖A‖)*‖X.covariance t‖*‖Ahat-A‖ +
      (‖Bhat‖^2*Fhat.errorBudget F t mf + (‖Bhat‖+‖B‖)*‖F.covariance t‖*‖Bhat-B‖) +
      Ehat.errorBudget E t me :=
  epoetCovariance_error_le _ _ _ _ _ _ _ _ _ _
    (DCCVolatilityBlock.covariance_error_le Xhat X t hx)
    (DCCVolatilityBlock.covariance_error_le Fhat F t hf)
    (DCCVolatilityBlock.covariance_error_le Ehat E t he)

/-- Equation (3.14), given the sample covariance Z of the devolatilized
residuals. This keeps the sample covariance convention used for Z explicit. -/
def residualThresholdLevels {T : ℕ} (u : Fin T → Fin p → ℝ)
    (Z : Matrix (Fin p) (Fin p) ℝ) (c rate : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => c*rate*Real.sqrt
    ((T : ℝ)⁻¹ * ∑ s : Fin T, (u s i*u s j-Z i j)^2)

/-- The original soft threshold in (3.13) leaves the diagonal unchanged. -/
def thresholdedResidualTarget {T : ℕ} (u : Fin T → Fin p → ℝ)
    (Z : Matrix (Fin p) (Fin p) ℝ) (c rate : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  offDiagonalThreshold softThreshold (residualThresholdLevels u Z c rate) Z

theorem thresholdedResidualTarget_diagonal {T : ℕ} (u : Fin T → Fin p → ℝ)
    (Z : Matrix (Fin p) (Fin p) ℝ) (c rate : ℝ) (i : Fin p) :
    thresholdedResidualTarget u Z c rate i i = Z i i :=
  offDiagonalThreshold_diagonal _ _ _ _

/-- The high-probability thresholding margin and the possible population
targeting bias enter the fitted residual DCC recursion separately. -/
theorem thresholdedResidualTarget_error_le {T : ℕ} (u : Fin T → Fin p → ℝ)
    (Z mean target : Matrix (Fin p) (Fin p) ℝ) {c rate q Λ sparsity : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ rate) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hΛ : 0 ≤ Λ) (hs : 0 ≤ sparsity)
    (hZ : ∀ i j, Z i j = Z j i) (hMean : ∀ i j, mean i j = mean j i)
    (hUpper : ∀ i j, residualThresholdLevels u Z c rate i j ≤ Λ)
    (hMargin : ∀ i j, |Z i j - mean i j| ≤ residualThresholdLevels u Z c rate i j / 2)
    (hDiag : ∀ i, residualThresholdLevels u Z c rate i i ≤ |mean i i|)
    (hSparse : ∀ i, ∑ j, |mean i j|^q ≤ sparsity) :
    ‖thresholdedResidualTarget u Z c rate-target‖ ≤
      3 * (Λ^(1-q)*sparsity) + ‖mean-target‖ := by
  let L := residualThresholdLevels u Z c rate
  have hSym (i j : Fin p) : L i j = L j i := by
    have hsum : (∑ s : Fin T, (u s i*u s j-Z i j)^2) =
        ∑ s : Fin T, (u s j*u s i-Z j i)^2 :=
      Finset.sum_congr rfl fun s _ => by rw [hZ i j,mul_comm (u s i) (u s j)]
    simp only [L,residualThresholdLevels,Matrix.of_apply,hsum]
  have hNonneg (i j : Fin p) : 0 ≤ L i j := by
    change 0 ≤ c*rate*Real.sqrt _
    positivity
  have hSoft := offDiagonalThreshold_margin_opNorm_bound softThreshold_rule.toThresholdRule
    mean Z L hMean hZ hSym hq₀ hq₁ hΛ hs hNonneg hUpper hMargin hDiag hSparse
  exact (target_error_le (thresholdedResidualTarget u Z c rate) mean target).trans
    (add_le_add hSoft le_rfl)

/-- With equal target diagonals and the other inputs fixed, normalization
retains the target shift as an explicit scaled congruence. -/
theorem conditionalCovariance_target_shift (d : DCCInputs p) (v : Fin p → ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (t : ℕ) (hb : d.b ≠ 1)
    (hDiag : ∀ i, S i i = d.target i i) :
    conditionalCovariance v (rawState {d with target := S} t)-conditionalCovariance v (rawState d t) =
      ((1-d.a-d.b)*((1-d.b^t)/(1-d.b))) •
        (diagonalScale v (rawState d t)*(S-d.target)*diagonalScale v (rawState d t)) := by
  let Q := rawState d t
  let Q' := rawState {d with target := S} t
  let c := (1-d.a-d.b)*((1-d.b^t)/(1-d.b))
  have hQ : Q'-Q = c • (S-d.target) := rawState_target_shift d S t hb
  have hDiagQ (i : Fin p) : Q' i i = Q i i := by
    have h := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i i) hQ
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hDiag,sub_self,mul_zero] at h
    exact sub_eq_zero.mp h
  have hScale : diagonalScale v Q' = diagonalScale v Q :=
    congrArg Matrix.diagonal (funext fun i => by rw [hDiagQ])
  change diagonalScale v Q'*Q'*diagonalScale v Q'-diagonalScale v Q*Q*diagonalScale v Q = _
  rw [hScale,← Matrix.sub_mul,← Matrix.mul_sub,hQ,Matrix.mul_smul,Matrix.smul_mul]

/-- A small time-averaged shock reconstruction error alone cannot guarantee
the last covariance forecast is accurate, even with fixed correct coefficients,
unit marginal standard deviations and identical recursive targets. -/
theorem lastShock_error_not_controlled_by_average (T : ℕ) :
    ∃ fit truth : DCCVolatilityBlock 2,
      fit.inputs.a = truth.inputs.a ∧ fit.inputs.b = truth.inputs.b ∧
      fit.inputs.target = truth.inputs.target ∧ fit.inputs.initial = truth.inputs.initial ∧
      (∀ s, fit.stdev s = truth.stdev s) ∧
      ((∑ s ∈ Finset.range (T+1), ∑ i, (fit.inputs.shock s i-truth.inputs.shock s i)^2) /
          ((T+1 : ℕ) : ℝ) = 4 / ((T+1 : ℕ) : ℝ)) ∧
      (1/2 : ℝ) ≤ ‖fit.covariance (T+1)-truth.covariance (T+1)‖ := by
  let z : Fin 2 → ℝ := ![1,1]
  let w : Fin 2 → ℝ := ![-1,1]
  let truth : DCCVolatilityBlock 2 := ⟨⟨1/4,0,1,fun _ => z,1⟩,fun _ => z⟩
  let fit : DCCVolatilityBlock 2 :=
    {truth with inputs := {truth.inputs with shock := fun s => if s = T then w else z}}
  refine ⟨fit,truth,rfl,rfl,rfl,rfl,fun _ => rfl,?_,?_⟩
  · have hZero : (∑ s ∈ Finset.range T,
        ∑ i, (fit.inputs.shock s i-truth.inputs.shock s i)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hn : s ≠ T := (Finset.mem_range.mp hs).ne
      simp [fit,truth,hn]
    rw [Finset.sum_range_succ,hZero,zero_add]
    norm_num [fit,truth,z,w,Fin.sum_univ_two]
  · have hFit : rawState fit.inputs (T+1) =
        (3/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1/4 : ℝ) • Matrix.vecMulVec w w := by
      norm_num [rawState,fit,truth]
    have hTruth : rawState truth.inputs (T+1) =
        (3/4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1/4 : ℝ) • Matrix.vecMulVec z z := by
      norm_num [rawState,truth]
    have hFitMatrix : rawState fit.inputs (T+1) = !![1,-1/4; -1/4,1] := by
      rw [hFit]
      ext i j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      fin_cases i <;> fin_cases j <;> norm_num [w,Matrix.one_apply]
    have hTruthMatrix : rawState truth.inputs (T+1) = !![1,1/4; 1/4,1] := by
      rw [hTruth]
      ext i j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      fin_cases i <;> fin_cases j <;> norm_num [z,Matrix.one_apply]
    have hEntry : (fit.covariance (T+1)-truth.covariance (T+1)) 0 1 = -1/2 := by
      change (conditionalCovariance z (rawState fit.inputs (T+1)) -
          conditionalCovariance z (rawState truth.inputs (T+1))) 0 1 = _
      rw [hFitMatrix,hTruthMatrix]
      norm_num [conditionalCovariance,diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.sub_apply,z]
    have h := matrix_entry_abs_le_operator_norm (fit.covariance (T+1)-truth.covariance (T+1)) 0 1
    norm_num [hEntry] at h
    exact h

end
end PoetFormal.DCC
