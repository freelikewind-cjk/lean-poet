import PoetFormal.DCCMarginalGarch

/-! The GARCH variances and data used in the standardized DCC shocks and
empirical target in Dai and Matsuda's Appendix A, Fig. A.1. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

variable {d p q : ℕ}

def MarginalGarchInputs.stdev (g : MarginalGarchInputs d p q) (t : ℤ) : Fin d → ℝ :=
  fun i => Real.sqrt (g.variance t i)

def standardizedMarginalShock (g : MarginalGarchInputs d p q) (t : ℤ) : Fin d → ℝ :=
  fun i => g.data t i / g.stdev t i

/-- A common variance floor controls the error of the actual square-root
standard deviations in the output covariance. -/
theorem marginalStdev_error_le (fit truth : MarginalGarchInputs d p q) (t : ℤ) {m : ℝ}
    (hm : 0 < m) (hfit : ∀ i, m ≤ fit.variance t i) (htrue : ∀ i, m ≤ truth.variance t i) :
    ‖fit.stdev t - truth.stdev t‖ ≤ ‖fit.variance t - truth.variance t‖ / (2 * Real.sqrt m) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let x := fit.variance t i
  let y := truth.variance t i
  have hpos : 0 < Real.sqrt x + Real.sqrt y :=
    add_pos (Real.sqrt_pos.2 (hm.trans_le (hfit i))) (Real.sqrt_pos.2 (hm.trans_le (htrue i)))
  have heq : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x-y := by
    nlinarith only [Real.sq_sqrt (hm.trans_le (hfit i)).le, Real.sq_sqrt (hm.trans_le (htrue i)).le]
  have hnum : |Real.sqrt x - Real.sqrt y| = |x-y| / (Real.sqrt x + Real.sqrt y) := by
    apply (eq_div_iff hpos.ne').2
    simpa only [abs_mul, abs_of_pos hpos] using congrArg abs heq
  have hden : 2*Real.sqrt m ≤ Real.sqrt x + Real.sqrt y := by
    rw [two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (hfit i)) (Real.sqrt_le_sqrt (htrue i))
  have hentry : |x-y| ≤ ‖fit.variance t-truth.variance t‖ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using
      norm_le_pi_norm (fit.variance t-truth.variance t) i
  change ‖Real.sqrt x - Real.sqrt y‖ ≤ _
  rw [Real.norm_eq_abs,hnum]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden).trans
    (div_le_div_of_nonneg_right hentry (by positivity))

private def marginalShockScale (g : MarginalGarchInputs d p q) (t : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  diagonalScale (fun _ => 1) (Matrix.diagonal (g.variance t))

private theorem standardizedMarginalShock_eq_mulVec (g : MarginalGarchInputs d p q) (t : ℤ) :
    standardizedMarginalShock g t = marginalShockScale g t *ᵥ g.data t := by
  ext i
  rw [marginalShockScale,diagonalScale,Matrix.mulVec_diagonal,Matrix.diagonal_apply_eq]
  simp [standardizedMarginalShock,MarginalGarchInputs.stdev,div_eq_mul_inv,mul_comm]

/-- The two errors before DCC normalization are the error of the fitted
input and the error of its GARCH variance. -/
def marginalShockErrorBudget (fit truth : MarginalGarchInputs d p q) (t : ℤ) (m : ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fit.data t-truth.data t)‖ / Real.sqrt m +
    ‖WithLp.toLp 2 (truth.data t)‖ * ‖fit.variance t-truth.variance t‖ / (2*(Real.sqrt m)^3)

theorem standardizedMarginalShock_error_le (fit truth : MarginalGarchInputs d p q) (t : ℤ)
    {m : ℝ} (hm : 0 < m) (hfit : ∀ i, m ≤ fit.variance t i) (htrue : ∀ i, m ≤ truth.variance t i) :
    ‖WithLp.toLp 2 (standardizedMarginalShock fit t-standardizedMarginalShock truth t)‖ ≤
      marginalShockErrorBudget fit truth t m := by
  let W := marginalShockScale fit t
  let V := marginalShockScale truth t
  have hfitDiag (i : Fin d) : m ≤ Matrix.diagonal (fit.variance t) i i := by simpa using hfit i
  have htrueDiag (i : Fin d) : m ≤ Matrix.diagonal (truth.variance t) i i := by simpa using htrue i
  have hOnes : ‖fun _ : Fin d => (1 : ℝ)‖ ≤ 1 := by simpa using (pi_norm_const_le (ι := Fin d) (1 : ℝ))
  have hW : ‖W‖ ≤ 1 / Real.sqrt m :=
    (diagonalScale_opNorm_le _ _ hm hfitDiag).trans
      (div_le_div_of_nonneg_right hOnes (Real.sqrt_nonneg _))
  have hWV : ‖W-V‖ ≤ ‖fit.variance t-truth.variance t‖ / (2*(Real.sqrt m)^3) := by
    have h := diagonalScale_error_le (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (Matrix.diagonal (fit.variance t)) (Matrix.diagonal (truth.variance t)) hm hfitDiag htrueDiag
    simp only [sub_self,norm_zero,zero_div,zero_add,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal] at h
    exact h.trans (div_le_div_of_nonneg_right
      (by simpa only [one_mul,Pi.sub_def] using
        mul_le_mul_of_nonneg_right hOnes (norm_nonneg (fit.variance t-truth.variance t)))
      (by positivity))
  have hsplit : standardizedMarginalShock fit t-standardizedMarginalShock truth t =
      W *ᵥ (fit.data t-truth.data t) + (W-V) *ᵥ truth.data t := by
    rw [standardizedMarginalShock_eq_mulVec,standardizedMarginalShock_eq_mulVec]
    change W *ᵥ fit.data t - V *ᵥ truth.data t = _
    simp only [Matrix.mulVec_sub,Matrix.sub_mulVec]
    abel
  have h1 : ‖WithLp.toLp 2 (W *ᵥ (fit.data t-truth.data t))‖ ≤
      ‖W‖ * ‖WithLp.toLp 2 (fit.data t-truth.data t)‖ :=
    Matrix.l2_opNorm_mulVec W (WithLp.toLp 2 (fit.data t-truth.data t))
  have h2 : ‖WithLp.toLp 2 ((W-V) *ᵥ truth.data t)‖ ≤ ‖W-V‖ * ‖WithLp.toLp 2 (truth.data t)‖ :=
    Matrix.l2_opNorm_mulVec (W-V) (WithLp.toLp 2 (truth.data t))
  rw [hsplit,WithLp.toLp_add]
  calc
    _ ≤ ‖W‖ * ‖WithLp.toLp 2 (fit.data t-truth.data t)‖ +
        ‖W-V‖ * ‖WithLp.toLp 2 (truth.data t)‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ (1/Real.sqrt m) * ‖WithLp.toLp 2 (fit.data t-truth.data t)‖ +
        (‖fit.variance t-truth.variance t‖ / (2*(Real.sqrt m)^3)) * ‖WithLp.toLp 2 (truth.data t)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hWV (norm_nonneg _))
    _ = marginalShockErrorBudget fit truth t m := by unfold marginalShockErrorBudget; ring

theorem standardizedMarginalShock_outer_error_le (fit truth : MarginalGarchInputs d p q) (t : ℤ)
    {m : ℝ} (hm : 0 < m) (hfit : ∀ i, m ≤ fit.variance t i) (htrue : ∀ i, m ≤ truth.variance t i) :
    ‖Matrix.vecMulVec (standardizedMarginalShock fit t) (standardizedMarginalShock fit t) -
        Matrix.vecMulVec (standardizedMarginalShock truth t) (standardizedMarginalShock truth t)‖ ≤
      (‖WithLp.toLp 2 (standardizedMarginalShock fit t)‖ +
        ‖WithLp.toLp 2 (standardizedMarginalShock truth t)‖) * marginalShockErrorBudget fit truth t m :=
  (shockOuter_error_le _ _).trans
    (mul_le_mul_of_nonneg_left (standardizedMarginalShock_error_le fit truth t hm hfit htrue) (by positivity))

/-- Sample row s uses period s+1, so the fitted target uses periods 1 to T. -/
def standardizedShockSample (g : MarginalGarchInputs d p q) (T : ℕ) (s : Fin T) : Fin d → ℝ :=
  standardizedMarginalShock g ((s.val : ℤ)+1)

def standardizedShockTarget (g : MarginalGarchInputs d p q) (T : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  residualSampleCovariance (Matrix.of fun i s => standardizedShockSample g T s i)

/-- Both factor blocks use the uncentered second moment in Appendix A. -/
theorem standardizedShockTarget_entry (g : MarginalGarchInputs d p q) (T : ℕ) (i j : Fin d) :
    standardizedShockTarget g T i j =
      (T : ℝ)⁻¹ * ∑ s : Fin T, standardizedShockSample g T s i * standardizedShockSample g T s j := by
  simp only [standardizedShockTarget,residualSampleCovariance,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]

/-- Rowwise mean-square errors control the fitted empirical target entrywise.
These bounds can be used at the residual threshold scale without a factor
proportional to the dimension. -/
theorem standardizedShockTarget_entry_error_le (fit truth : MarginalGarchInputs d p q)
    {T : ℕ} (hT : 0 < T) {v e : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e)
    (hTruth : ∀ i, (∑ s : Fin T, (standardizedShockSample truth T s i)^2)/(T : ℝ) ≤ v)
    (hError : ∀ i, (∑ s : Fin T,
      (standardizedShockSample fit T s i-standardizedShockSample truth T s i)^2)/(T : ℝ) ≤ e)
    (i j : Fin d) :
    |(standardizedShockTarget fit T-standardizedShockTarget truth T) i j| ≤ 2*Real.sqrt (v*e)+e := by
  let U : Matrix (Fin d) (Fin T) ℝ := Matrix.of fun i s => standardizedShockSample truth T s i
  let V : Matrix (Fin d) (Fin T) ℝ := Matrix.of fun i s => standardizedShockSample fit T s i
  have hU (i : Fin d) : rowMeanEnergy U i ≤ v := hTruth i
  have hUV (i : Fin d) : rowMeanEnergy (U-V) i ≤ e := by
    simpa only [rowMeanEnergy,U,V,Matrix.sub_apply,Matrix.of_apply,sub_sq_comm] using hError i
  exact residualSampleCovariance_perturbation U V hT hv he hU hUV i j

/-- The residual block uses the same uncentered moment with the paper's
adaptive off-diagonal soft threshold. -/
def standardizedResidualTarget (g : MarginalGarchInputs d p q) (T : ℕ) (c rate : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  thresholdedResidualTarget (standardizedShockSample g T) (standardizedShockTarget g T) c rate

theorem standardizedResidualTarget_diagonal (g : MarginalGarchInputs d p q) (T : ℕ) (c rate : ℝ)
    (i : Fin d) : standardizedResidualTarget g T c rate i i = standardizedShockTarget g T i i :=
  thresholdedResidualTarget_diagonal _ _ _ _ _

/-- Uses the fitted or true GARCH data in both places in (2.6)–(2.7).
State zero precedes the sample window and shock t updates state t+1. -/
def dccBlockFromGarch (g : MarginalGarchInputs d p q) (a b : ℝ)
    (target initial : Matrix (Fin d) (Fin d) ℝ) : DCCVolatilityBlock d :=
  ⟨⟨a,b,target,fun t => standardizedMarginalShock g t,initial⟩, fun t => g.stdev t⟩

/-- DCC parameters and initialization for a path with marginal GARCH inputs. -/
structure DCCGarchPath (d p q : ℕ) where
  marginal : MarginalGarchInputs d p q
  a : ℝ
  b : ℝ
  target : Matrix (Fin d) (Fin d) ℝ
  initial : Matrix (Fin d) (Fin d) ℝ

def DCCGarchPath.block (g : DCCGarchPath d p q) : DCCVolatilityBlock d :=
  dccBlockFromGarch g.marginal g.a g.b g.target g.initial

def DCCGarchPath.rawBudget (fit truth : DCCGarchPath d p q) (t : ℕ) (u : ℝ) : ℝ :=
  fit.b^t * ‖fit.initial-truth.initial‖ +
    ∑ s ∈ Finset.range t, fit.b^(t-1-s) *
      ((1-fit.a-fit.b)*‖fit.target-truth.target‖ +
       fit.a * ((‖WithLp.toLp 2 (fit.block.inputs.shock s)‖ +
         ‖WithLp.toLp 2 (truth.block.inputs.shock s)‖) * marginalShockErrorBudget fit.marginal truth.marginal s u) +
       |fit.a-truth.a| * ‖Matrix.vecMulVec (truth.block.inputs.shock s) (truth.block.inputs.shock s)-truth.target‖ +
       |fit.b-truth.b| * ‖rawState truth.block.inputs s-truth.target‖)

/-- The error of each actual GARCH shock enters at the correct time in the
DCC state. A bound on the final GARCH variances alone does not suffice. -/
theorem DCCGarchPath.rawState_error_le (fit truth : DCCGarchPath d p q) (t : ℕ) {u : ℝ}
    (hu : 0 < u) (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (ht : 0 ≤ 1-fit.a-fit.b)
    (hf : ∀ (s : ℕ), s < t → ∀ i, u ≤ fit.marginal.variance s i)
    (hr : ∀ (s : ℕ), s < t → ∀ i, u ≤ truth.marginal.variance s i) :
    ‖rawState fit.block.inputs t-rawState truth.block.inputs t‖ ≤ fit.rawBudget truth t u := by
  have h := PoetFormal.DCC.rawState_error_le fit.block.inputs truth.block.inputs t ha hb ht
  refine h.trans ?_
  unfold rawErrorBudget DCCGarchPath.rawBudget
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
  have hs' := Finset.mem_range.mp hs
  have hShock := standardizedMarginalShock_outer_error_le fit.marginal truth.marginal s
    hu (hf s hs') (hr s hs')
  unfold rawStepError
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hShock ha)) le_rfl) le_rfl

def DCCGarchPath.errorBudget (fit truth : DCCGarchPath d p q) (t : ℕ) (u m : ℝ) : ℝ :=
  let dhat := fit.marginal.stdev t
  let d := truth.marginal.stdev t
  let E := fit.rawBudget truth t u
  (‖dhat‖/Real.sqrt m)^2*E +
    ((‖dhat‖+‖d‖)/Real.sqrt m)*‖rawState truth.block.inputs t‖ *
      ((‖fit.marginal.variance t-truth.marginal.variance t‖ / (2*Real.sqrt u))/Real.sqrt m +
        ‖d‖*E/(2*(Real.sqrt m)^3))

structure DCCGarchControl (fit truth : DCCGarchPath d p q) (t : ℕ) (u m : ℝ) : Prop where
  dcc : DCCBlockControl fit.block truth.block t m
  marginal_floor_pos : 0 < u
  fitted_variance : ∀ (s : ℕ), s ≤ t → ∀ i, u ≤ fit.marginal.variance s i
  true_variance : ∀ (s : ℕ), s ≤ t → ∀ i, u ≤ truth.marginal.variance s i

/-- In each block of (3.15), the same estimated marginal variances enter
the past standardized shocks and the current covariance rescaling. -/
theorem DCCGarchPath.covariance_error_le (fit truth : DCCGarchPath d p q) (t : ℕ)
    {u m : ℝ} (h : DCCGarchControl fit truth t u m) :
    ‖fit.block.covariance t-truth.block.covariance t‖ ≤ fit.errorBudget truth t u m := by
  have hraw := fit.rawState_error_le truth t h.marginal_floor_pos h.dcc.shock_weight_nonneg
    h.dcc.persistence_nonneg h.dcc.target_weight_nonneg
    (fun s hs => h.fitted_variance s hs.le) (fun s hs => h.true_variance s hs.le)
  have hResult := conditionalCovariance_error_le (fit.marginal.stdev t) (truth.marginal.stdev t)
    _ _ h.dcc.floor_pos h.dcc.fit_diagonal h.dcc.true_diagonal hraw
  refine hResult.trans ?_
  dsimp only [DCCGarchPath.errorBudget]
  have hs := marginalStdev_error_le fit.marginal truth.marginal t h.marginal_floor_pos
    (h.fitted_variance t le_rfl) (h.true_variance t le_rfl)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)) le_rfl) (by positivity))

variable {r k px qx pf qf pe qe : ℕ}

/-- The residual path entering the marginal GARCH fit in step 3 of the
paper is computed from the same returns and the observed and latent factors. -/
def mixedEpoetResidual (A : Matrix (Fin d) (Fin r) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (y : Fin d → ℝ) (x : Fin r → ℝ) (f : Fin k → ℝ) : Fin d → ℝ :=
  y - A *ᵥ x - B *ᵥ f

theorem mixedEpoetResidual_error_le (Ahat A : Matrix (Fin d) (Fin r) ℝ)
    (Bhat B : Matrix (Fin d) (Fin k) ℝ) (y : Fin d → ℝ) (x : Fin r → ℝ) (fhat f : Fin k → ℝ) :
    ‖WithLp.toLp 2 (mixedEpoetResidual Ahat Bhat y x fhat - mixedEpoetResidual A B y x f)‖ ≤
      ‖Ahat-A‖ * ‖WithLp.toLp 2 x‖ + ‖Bhat-B‖ * ‖WithLp.toLp 2 f‖ +
        ‖Bhat‖ * ‖WithLp.toLp 2 (fhat-f)‖ := by
  have hsplit : mixedEpoetResidual Ahat Bhat y x fhat - mixedEpoetResidual A B y x f =
      -((Ahat-A) *ᵥ x) + -((Bhat-B) *ᵥ f) + -(Bhat *ᵥ (fhat-f)) := by
    simp only [mixedEpoetResidual,Matrix.sub_mulVec,Matrix.mulVec_sub]
    abel
  have hA : ‖WithLp.toLp 2 ((Ahat-A) *ᵥ x)‖ ≤ ‖Ahat-A‖ * ‖WithLp.toLp 2 x‖ :=
    Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 x)
  have hB : ‖WithLp.toLp 2 ((Bhat-B) *ᵥ f)‖ ≤ ‖Bhat-B‖ * ‖WithLp.toLp 2 f‖ :=
    Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 f)
  have hf : ‖WithLp.toLp 2 (Bhat *ᵥ (fhat-f))‖ ≤ ‖Bhat‖ * ‖WithLp.toLp 2 (fhat-f)‖ :=
    Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 (fhat-f))
  rw [hsplit]
  simp only [WithLp.toLp_add,WithLp.toLp_neg]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (by simpa only [norm_neg] using add_le_add hA hB))
    (by simpa only [norm_neg] using hf))

/-- Evaluate (3.15) at period t with the fitted targets of Appendix A.
The two factor blocks use raw empirical moments and only the residual block
uses the threshold of (3.13)–(3.14). -/
def dccEpoetFittedGarch (A : Matrix (Fin d) (Fin r) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (X : DCCGarchPath r px qx) (F : DCCGarchPath k pf qf) (E : DCCGarchPath d pe qe)
    (T t : ℕ) (c rate : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let X' := {X with target := standardizedShockTarget X.marginal T}
  let F' := {F with target := standardizedShockTarget F.marginal T}
  let E' := {E with target := standardizedResidualTarget E.marginal T c rate}
  epoetCovariance A B (X'.block.covariance t) (F'.block.covariance t) (E'.block.covariance t)

/-- The original joint covariance formula, with all three marginal variance
and standardized shock paths included in its finite-sample error. -/
theorem dccEpoetFittedGarch_error_le
    (Ahat A : Matrix (Fin d) (Fin r) ℝ) (Bhat B : Matrix (Fin d) (Fin k) ℝ)
    (Xhat X : DCCGarchPath r px qx) (Fhat F : DCCGarchPath k pf qf) (Ehat E : DCCGarchPath d pe qe)
    (T t : ℕ) (c rate : ℝ) {ux uf ue mx mf me : ℝ}
    (hx : DCCGarchControl {Xhat with target := standardizedShockTarget Xhat.marginal T} X t ux mx)
    (hf : DCCGarchControl {Fhat with target := standardizedShockTarget Fhat.marginal T} F t uf mf)
    (he : DCCGarchControl {Ehat with target := standardizedResidualTarget Ehat.marginal T c rate} E t ue me) :
    ‖dccEpoetFittedGarch Ahat Bhat Xhat Fhat Ehat T t c rate -
        epoetCovariance A B (X.block.covariance t) (F.block.covariance t) (E.block.covariance t)‖ ≤
      ‖Ahat‖^2*({Xhat with target := standardizedShockTarget Xhat.marginal T} : DCCGarchPath r px qx).errorBudget X t ux mx +
      (‖Ahat‖+‖A‖)*‖X.block.covariance t‖*‖Ahat-A‖ +
      (‖Bhat‖^2*({Fhat with target := standardizedShockTarget Fhat.marginal T} : DCCGarchPath k pf qf).errorBudget F t uf mf +
        (‖Bhat‖+‖B‖)*‖F.block.covariance t‖*‖Bhat-B‖) +
      ({Ehat with target := standardizedResidualTarget Ehat.marginal T c rate} : DCCGarchPath d pe qe).errorBudget E t ue me :=
  epoetCovariance_error_le _ _ _ _ _ _ _ _ _ _
    (DCCGarchPath.covariance_error_le _ _ _ hx)
    (DCCGarchPath.covariance_error_le _ _ _ hf)
    (DCCGarchPath.covariance_error_le _ _ _ he)

end
end PoetFormal.DCC
