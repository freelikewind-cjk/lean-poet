import PoetFormal.DCCJointResidualRefit
import PoetFormal.DCCBiasPrincipalBlock

/-! The observed factor and the latent factor terms in equation (3.15)
cannot absorb the lower bound on the selected residual block. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

private def unitFactorGarchParam : MarginalQmlParam := ⟨(5/8, 1/8, 1/4), by
  change ((1/4 : ℝ) ≤ 5/8 ∧ (0 : ℝ) ≤ 1/8 ∧ (0 : ℝ) ≤ 1/4) ∧
    ((5/8 : ℝ) ≤ 1 ∧ (1/8 : ℝ) ≤ 1/4 ∧ (1/4 : ℝ) ≤ 1/2)
  norm_num⟩

private theorem marginalFactorLoss_ge_one {v x : ℝ} (hv : 0 < v) (hx : x ^ 2 = 1) :
    1 ≤ marginalGaussianLoss v x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at h
  unfold marginalGaussianLoss
  rw [hx, one_div]
  linarith

private theorem marginalFactorLoss_strict {v x : ℝ} (hv : 0 < v) (hx : x ^ 2 = 1)
    (hne : v ≠ 1) : 1 < marginalGaussianLoss v x := by
  have hi : v⁻¹ ≠ 1 := by
    intro he
    apply hne
    simpa using congrArg Inv.inv he
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hv) hi
  rw [Real.log_inv] at h
  unfold marginalGaussianLoss
  rw [hx, one_div]
  linarith

private theorem marginalVariance_eq_one_of_sum_eq_one (θ : MarginalQmlParam)
    (x : ℕ → ℝ) (hSum : θ.val.1 + θ.val.2.1 + θ.val.2.2 = 1)
    (k : ℕ) (hx : ∀ j < k, x j ^ 2 = 1) : marginalQmlVariance θ x k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [marginalQmlVariance, hx k (Nat.lt_succ_self k), ih (fun j hj => hx j (by omega)),
      mul_one, mul_one, hSum]

/-- Exact factor QML on a unit-square sample gives variance one at each
fitted date and the next date for every global minimizer. -/
theorem observedUnitFactor_qml_variance_eq_one (θ : MarginalQmlParam) (x : ℕ → ℝ)
    {n : ℕ} (hn : 2 ≤ n) (hx : ∀ j < n, x j ^ 2 = 1)
    (hFit : ∀ ψ : MarginalQmlParam, marginalQmlLoss θ x n ≤ marginalQmlLoss ψ x n) :
    ∀ k ≤ n, marginalQmlVariance θ x k = 1 := by
  have hTest (k : ℕ) (hk : k < n) : marginalQmlVariance unitFactorGarchParam x k = 1 :=
    marginalVariance_eq_one_of_sum_eq_one _ x (by norm_num [unitFactorGarchParam]) k
      (fun j hj => hx j (hj.trans hk))
  have hBest : marginalQmlLoss unitFactorGarchParam x n = 1 := by
    unfold marginalQmlLoss
    rw [show (∑ k ∈ Finset.range n,
      marginalGaussianLoss (marginalQmlVariance unitFactorGarchParam x k) (x k)) =
      ∑ _ ∈ Finset.range n, (1 : ℝ) from by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        simp [marginalGaussianLoss, hTest k hk', hx k hk']]
    simp [Nat.ne_of_gt (by omega : 0 < n)]
  have hS : (∑ k ∈ Finset.range n, marginalGaussianLoss (marginalQmlVariance θ x k) (x k)) ≤ (n : ℝ) := by
    have h := hFit unitFactorGarchParam
    rw [hBest, marginalQmlLoss, div_le_iff₀ (by exact_mod_cast (by omega : 0 < n)), one_mul] at h
    exact h
  have hAll : ∀ k ∈ Finset.range n, 0 ≤ marginalGaussianLoss (marginalQmlVariance θ x k) (x k) - 1 := by
    intro k hk
    exact sub_nonneg.mpr (marginalFactorLoss_ge_one
      ((by norm_num : 0 < (1/4 : ℝ)).trans_le (marginalQmlVariance_floor _ _ _)) (hx k (Finset.mem_range.mp hk)))
  have hV1 : marginalQmlVariance θ x 1 = 1 := by
    by_contra h
    have hStrict := marginalFactorLoss_strict
      ((by norm_num : 0 < (1/4 : ℝ)).trans_le (marginalQmlVariance_floor θ x 1))
      (hx 1 (by omega)) h
    have hLe := Finset.single_le_sum hAll (Finset.mem_range.mpr (by omega : 1 < n))
    rw [Finset.sum_sub_distrib] at hLe
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hLe
    linarith
  have hSum : θ.val.1 + θ.val.2.1 + θ.val.2.2 = 1 := by
    simpa [marginalQmlVariance, hx 0 (by omega)] using hV1
  intro k hk
  exact marginalVariance_eq_one_of_sum_eq_one θ x hSum k (fun j hj => hx j (hj.trans_le hk))

theorem observedUnitFactor_qml_forecast_eq_one (θ : MarginalQmlParam) (x : ℕ → ℝ)
    {n : ℕ} (hn : 2 ≤ n) (hx : ∀ j < n, x j ^ 2 = 1)
    (hFit : ∀ ψ : MarginalQmlParam, marginalQmlLoss θ x n ≤ marginalQmlLoss ψ x n) :
    marginalQmlVariance θ x n = 1 :=
  observedUnitFactor_qml_variance_eq_one θ x hn hx hFit n le_rfl

def jointObservedLoading {N : ℕ → ℕ} (rows : ∀ n, Fin 2 → Fin (N n))
    (Y : ∀ n, SeedPath 3 → SignState n → Matrix (Fin n) (Fin (N n)) ℝ)
    (n : ℕ) (w : JointBiasPath) (i : Fin 2) : ℝ :=
  let s := observedSignSample n w.1
  scalarFactorOLS (Y n w.2 s) (signVector s) (rows n i)

private theorem biasReturn_abs_le_three_halves (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    |biasVaryingReturn t ω i| ≤ (3/2 : ℝ) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num)

/-- The protected latent loadings vanish at every nonempty sample size,
and the two observable-factor loading estimates converge in probability. -/
theorem jointProtectedFit_loadings {N : ℕ → ℕ} (rows : ∀ n, Fin 2 → Fin (N n))
    (Y : ∀ n, SeedPath 3 → SignState n → Matrix (Fin n) (Fin (N n)) ℝ) (a : Fin 2 → ℝ)
    (hY : ∀ n ω s i (t : Fin n),
      Y n ω s t (rows n i) = signVector s t * a i + biasVaryingReturn ((t.val : ℤ) + 1) ω i)
    (η : ℕ → ℝ) (hη : ∀ n : ℕ, (n : ℝ) * (3/2) ≤ η n)
    (b : ∀ n, SeedPath 3 → SignState n → Fin (N n) → ℝ)
    (f : ∀ n, SeedPath 3 → SignState n → Fin n → ℝ)
    (hMin : ∀ n ω s, IsRankOneSofarMin (scalarFactorOLSResidual (Y n ω s) (signVector s))
      (η n) (b n ω s) (f n ω s)) :
    (∀ (n : ℕ), 0 < n → ∀ w : JointBiasPath, ∀ i, b n w.2 (observedSignSample n w.1) (rows n i) = 0) ∧
      TendstoInMeasure jointBiasLaw (jointObservedLoading rows Y) atTop (fun _ => a) := by
  let e (n : ℕ) (ω : SeedPath 3) (i : Fin 2) (t : Fin n) :=
    biasVaryingReturn ((t.val : ℤ) + 1) ω i
  have heM (n : ℕ) (i : Fin 2) (t : Fin n) : Measurable (fun ω => e n ω i t) :=
    (measurable_pi_apply i).comp (biasVaryingReturn_measurable _)
  have he (n : ℕ) (ω : SeedPath 3) (i : Fin 2) (t : Fin n) : |e n ω i t| ≤ 3/2 :=
    biasReturn_abs_le_three_halves _ ω i
  obtain ⟨E, hE, hBound, hLim⟩ := signedProtectedResidual_extraction_condition
    biasPathLaw N rows Y a e hY heM (by norm_num : (0 : ℝ) ≤ 3/2) he η hη b f hMin
  let err (n : ℕ) (w : JointBiasPath) := E n w.swap
  have hSwap : MeasurePreserving Prod.swap jointBiasLaw (biasPathLaw.prod observedSignPathLaw) :=
    Measure.measurePreserving_swap
  have hErr : TendstoInMeasure jointBiasLaw err atTop (fun _ => 0) :=
    tendstoInMeasure_pullback_zero hSwap E hLim
  have hZero (n : ℕ) (hn : 0 < n) (w : JointBiasPath) (i : Fin 2) :
      b n w.2 (observedSignSample n w.1) (rows n i) = 0 := by
    let s := observedSignSample n w.1
    have hs : rankOneScoreNormalized (signVector s) := by simp [rankOneScoreNormalized, signVector_sq]
    exact (rankOneSofar_ols_residual_protected hn (Y n w.2 s) (signVector s) (e n w.2 i) hs
      (rows n i) (a i) (hY n w.2 s i) (by norm_num : (0 : ℝ) ≤ 3/2) (he n w.2 i) (hη n)
      (hMin n w.2 s)).1
  refine ⟨hZero, tendstoInMeasure_iff_measureReal_norm.mpr fun δ hδ => ?_⟩
  have hTail := tendstoInMeasure_iff_measureReal_norm.mp hErr δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hTail
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  change δ ≤ ‖jointObservedLoading rows Y n w - a‖ at hw
  have hδle : δ ≤ err n w := by
    by_contra! heSmall
    apply (not_lt_of_ge hw)
    refine (pi_norm_lt_iff hδ).mpr fun i => ?_
    change |jointObservedLoading rows Y n w i - a i| < δ
    let s := observedSignSample n w.1
    let j : Fin n := ⟨0, hn⟩
    have hp := hBound n w.swap i j
    change |scalarFactorOLSResidual (Y n w.2 s) (signVector s) j (rows n i) -
      f n w.2 s j * b n w.2 s (rows n i) - e n w.2 i j| ≤ err n w at hp
    rw [hZero n hn w i, mul_zero, sub_zero] at hp
    have hid : scalarFactorOLSResidual (Y n w.2 s) (signVector s) j (rows n i) - e n w.2 i j =
        -(signVector s j * (jointObservedLoading rows Y n w i - a i)) := by
      simp only [scalarFactorOLSResidual, Matrix.of_apply, hY, jointObservedLoading, s, e]
      ring
    have hsgn : |signVector s j| = 1 := by
      cases hs : s j <;> norm_num [signVector, hs]
    rw [hid, abs_neg, abs_mul, hsgn, one_mul] at hp
    exact hp.trans_lt heSmall
  change δ ≤ ‖err n w - (0 : ℝ)‖
  have hErrNonneg : 0 ≤ err n w := hE n w.swap
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hErrNonneg]
  exact hδle

private theorem loadingOuter_tendsto
    {v : ℕ → JointBiasPath → Fin 2 → ℝ} {a : Fin 2 → ℝ}
    (hv : TendstoInMeasure jointBiasLaw v atTop (fun _ => a)) :
    TendstoInMeasure jointBiasLaw (fun n w => Matrix.vecMulVec (v n w) (v n w)) atTop
      (fun _ => Matrix.vecMulVec a a) := by
  let outer (u : Fin 2 → ℝ) := Matrix.vecMulVec u u
  have hc : Continuous outer := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).mul (continuous_apply j)
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hDist⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _))
    (tendstoInMeasure_iff_measureReal_dist.mp hv δ hδ)
  intro w hw
  change ε ≤ dist (outer (v n w)) (outer a) at hw
  exact le_of_not_gt fun hn => (not_lt_of_ge hw) (hDist hn)

def jointObservedFactorSample (n : ℕ) (w : JointBiasPath) (k : ℕ) : ℝ :=
  if h : k < n then signVector (observedSignSample n w.1) ⟨k, h⟩ else 0

def scalarLoadingColumn {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ => v i

/-- With one observable factor and zero fitted latent loadings on the
selected block, only the observable outer product can modify that block. -/
theorem epoetCovariance_unitFactor_principal {n k s : ℕ} (rows : Fin k → Fin n)
    (v : Fin n → ℝ) (B : Matrix (Fin n) (Fin s) ℝ)
    (F : Matrix (Fin s) (Fin s) ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j, B (rows i) j = 0) :
    (epoetCovariance (scalarLoadingColumn v) B 1 F E).submatrix rows rows =
      Matrix.vecMulVec (v ∘ rows) (v ∘ rows) + E.submatrix rows rows := by
  ext i j
  have hBF (l : Fin s) : (B * F) (rows i) l = 0 := by simp [Matrix.mul_apply, hB]
  simp [epoetCovariance, scalarLoadingColumn, Matrix.submatrix_apply, Matrix.mul_apply, hB, hBF,
    Matrix.vecMulVec_apply]

private theorem fullError_terminal_tail {N : ℕ → ℕ} (rows : ∀ n, Fin 2 ↪ Fin (N n))
    (W : ∀ n, JointBiasPath → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (R D : ℕ → JointBiasPath → Matrix (Fin 2) (Fin 2) ℝ)
    (hBlock : ∀ᶠ n in atTop, ∀ w, (W n w).submatrix (rows n) (rows n) = D n w + R n w)
    (hSmall : Tendsto (fun n => jointBiasLaw.real {w | (1/32000 : ℝ) ≤ ‖D n w‖}) atTop (𝓝 0))
    (hLower : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ jointBiasLaw.real {w | (1/16000 : ℝ) ≤ ‖R n w‖}) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ jointBiasLaw.real {w | (1/32000 : ℝ) ≤ ‖W n w‖} := by
  obtain ⟨c, hc, hLower⟩ := hLower
  have hSmall := hSmall.eventually (gt_mem_nhds (half_pos hc))
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [hBlock, hLower, hSmall] with n hn hLn hSn
  let B := {w | (1/32000 : ℝ) ≤ ‖W n w‖}
  let A := {w | (1/32000 : ℝ) ≤ ‖D n w‖}
  have hSub : {w | (1/16000 : ℝ) ≤ ‖R n w‖} ⊆ B ∪ A := by
    intro w hw
    by_contra hb
    have hProj := principalBlock_opNorm_le (rows n) (rows n).injective (W n w)
    have hRecover : R n w = (W n w).submatrix (rows n) (rows n) - D n w := by
      rw [hn w, add_sub_cancel_left]
    have hTri : ‖R n w‖ ≤ ‖W n w‖ + ‖D n w‖ := calc
      _ = ‖(W n w).submatrix (rows n) (rows n) - D n w‖ := congrArg norm hRecover
      _ ≤ ‖(W n w).submatrix (rows n) (rows n)‖ + ‖D n w‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hProj le_rfl
    have hb₁ : ‖W n w‖ < (1/32000 : ℝ) := lt_of_not_ge fun hh => hb (Or.inl hh)
    have hb₂ : ‖D n w‖ < (1/32000 : ℝ) := lt_of_not_ge fun hh => hb (Or.inr hh)
    change (1/16000 : ℝ) ≤ ‖R n w‖ at hw
    linarith
  have hm := (measureReal_mono (μ := jointBiasLaw) hSub).trans
    (measureReal_union_le (μ := jointBiasLaw) B A)
  change jointBiasLaw.real A < c/2 at hSn
  change c/2 ≤ jointBiasLaw.real B
  linarith

set_option maxHeartbeats 800000 in
/-- Any positive-probability lower bound for the fitted residual principal
block remains a lower bound for the total estimator, after a factor of two
in the threshold. This uses the actual scalar GARCH and OLS fits. -/
theorem jointSofar_totalForecast_terminal_risk
    {N : ℕ → ℕ} (rows : ∀ n, Fin 2 ↪ Fin (N n))
    (Y : ∀ n, SeedPath 3 → SignState n → Matrix (Fin n) (Fin (N n)) ℝ) (a : Fin 2 → ℝ)
    (hY : ∀ n ω s i (t : Fin n),
      Y n ω s t (rows n i) = signVector s t * a i + biasVaryingReturn ((t.val : ℤ)+1) ω i)
    (η : ℕ → ℝ) (hη : ∀ n : ℕ, (n : ℝ)*(3/2) ≤ η n)
    (b : ∀ n, SeedPath 3 → SignState n → Fin (N n) → ℝ)
    (f : ∀ n, SeedPath 3 → SignState n → Fin n → ℝ)
    (hMin : ∀ n ω s, IsRankOneSofarMin (scalarFactorOLSResidual (Y n ω s) (signVector s))
      (η n) (b n ω s) (f n ω s))
    (fit : ℕ → JointBiasPath → MarginalQmlParam)
    (hFit : ∀ n w q, marginalQmlLoss (fit n w) (jointObservedFactorSample n w) n ≤
      marginalQmlLoss q (jointObservedFactorSample n w) n)
    (F : ℕ → JointBiasPath → Matrix (Fin 1) (Fin 1) ℝ)
    (E truth : ∀ n, JointBiasPath → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hTruth : ∀ n w, (truth n w).submatrix (rows n) (rows n) =
      Matrix.vecMulVec a a + jointBiasConditionalCovariance a (↑(n+1) : ℤ) w)
    (hLower : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ jointBiasLaw.real {w | (1/16000 : ℝ) ≤
      ‖(E n w).submatrix (rows n) (rows n) - jointBiasConditionalCovariance a (↑(n+1) : ℤ) w‖}) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ jointBiasLaw.real {w |
      let s := observedSignSample n w.1
      let A := scalarLoadingColumn (scalarFactorOLS (Y n w.2 s) (signVector s))
      let B := scalarLoadingColumn (b n w.2 s)
      let X : Matrix (Fin 1) (Fin 1) ℝ := marginalQmlVariance (fit n w)
        (jointObservedFactorSample n w) n • 1
      (1/32000 : ℝ) ≤ ‖epoetCovariance A B X (F n w) (E n w) - truth n w‖} := by
  let v (n : ℕ) (w : JointBiasPath) :=
    scalarFactorOLS (Y n w.2 (observedSignSample n w.1)) (signVector (observedSignSample n w.1))
  let W (n : ℕ) (w : JointBiasPath) :=
    epoetCovariance (scalarLoadingColumn (v n w))
      (scalarLoadingColumn (b n w.2 (observedSignSample n w.1)))
      (marginalQmlVariance (fit n w) (jointObservedFactorSample n w) n • 1) (F n w) (E n w) - truth n w
  let Δ (n : ℕ) (w : JointBiasPath) :=
    Matrix.vecMulVec (jointObservedLoading (fun n => rows n) Y n w)
      (jointObservedLoading (fun n => rows n) Y n w) - Matrix.vecMulVec a a
  let R (n : ℕ) (w : JointBiasPath) :=
    (E n w).submatrix (rows n) (rows n) - jointBiasConditionalCovariance a (↑(n+1) : ℤ) w
  obtain ⟨hZero, hLoad⟩ := jointProtectedFit_loadings (fun n => rows n) Y a hY η hη b f hMin
  have hΔ := tendstoInMeasure_iff_measureReal_norm.mp (loadingOuter_tendsto hLoad)
    (1/32000) (by norm_num)
  have hSmall : Tendsto (fun n => jointBiasLaw.real {w | (1/32000 : ℝ) ≤ ‖Δ n w‖}) atTop (𝓝 0) := hΔ
  refine fullError_terminal_tail rows W R Δ ?_ hSmall hLower
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro w
  have hObs : marginalQmlVariance (fit n w) (jointObservedFactorSample n w) n = 1 := by
    refine observedUnitFactor_qml_forecast_eq_one _ _ hn ?_ (hFit n w)
    intro j hj
    simp [jointObservedFactorSample, hj, signVector_sq]
  have hh : ∀ i j, scalarLoadingColumn (b n w.2 (observedSignSample n w.1)) (rows n i) j = 0 :=
    fun i _ => hZero n (by omega) w i
  change (epoetCovariance (scalarLoadingColumn (v n w))
    (scalarLoadingColumn (b n w.2 (observedSignSample n w.1)))
    (marginalQmlVariance (fit n w) (jointObservedFactorSample n w) n • 1)
    (F n w) (E n w)).submatrix (rows n) (rows n) - (truth n w).submatrix (rows n) (rows n) = _
  rw [hObs, one_smul, epoetCovariance_unitFactor_principal _ _ _ _ _ hh, hTruth n w]
  rw [show v n w ∘ rows n = jointObservedLoading (fun n => rows n) Y n w from rfl]
  unfold Δ R
  abel

end
end PoetFormal.DCC
