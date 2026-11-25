import PoetFormal.ObservationError
import PoetFormal.Inverse

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section
namespace PoetFormal

def quadraticRisk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, matrixOperator A x⟫

theorem continuous_quadraticRisk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Continuous (quadraticRisk A) := by
  unfold quadraticRisk
  fun_prop

/-- Compactness, not positive definiteness of the thresholded estimate, ensures
the optimization problem has a minimizer. -/
theorem exists_quadraticRisk_minimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {F : Set (EuclideanSpace ℝ ι)}
    (hF : IsCompact F) (hne : F.Nonempty) :
    ∃ w ∈ F, ∀ v ∈ F, quadraticRisk A w ≤ quadraticRisk A v := by
  exact hF.exists_isMinOn hne (continuous_quadraticRisk A).continuousOn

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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Same-data decisions: no sample splitting and no independence of the observation
errors or the decision rule. The empirical optimization error is explicitly retained. -/
theorem noisy_decision_excess_confidence {n p : ℕ} (hn : 0 < n)
    (X e : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ t, Measurable (X t)) (hem : ∀ t, Measurable (e t))
    (hInd : iIndepFun X μ) {K u V E q m β R τ : ℝ} (hK : 0 < K)
    (hPsi : ∀ t i, HasOrliczPsi2Bound (fun ω => X t ω i) μ K)
    (hmean : ∀ t i, ∫ ω, X t ω i ∂μ = 0)
    (hcov : ∀ t i j, ∫ ω, X t ω i * X t ω j ∂μ = Sigma i j)
    (hu : 0 ≤ u) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hdiag : ∀ i, Sigma i i ≤ V)
    (herr : μ.real {ω | ∃ i, E < (∑ t, e t ω i ^ 2) / (n : ℝ)} ≤ β)
    (hq0 : 0 < q) (hq1 : q < 1) (hm0 : 0 ≤ m)
    (hm : ∀ i, ∑ j, |Sigma i j| ^ q ≤ m)
    (F : Set (EuclideanSpace ℝ (Fin p))) (wstar : EuclideanSpace ℝ (Fin p))
    (what : Ω → EuclideanSpace ℝ (Fin p)) (_hwMeas : Measurable what)
    (hR : 0 ≤ R) (_hτ : 0 ≤ τ)
    (hF : ∀ w ∈ F, ‖w‖ ≤ R) (hstar : wstar ∈ F) (hhat : ∀ ω, what ω ∈ F)
    (htrue : ∀ w ∈ F, quadraticRisk Sigma wstar ≤ quadraticRisk Sigma w)
    (hopt : ∀ ω, ∀ w ∈ F,
      quadraticRisk (sourceThresholdCovariance (X + e)
        (2 * noisyEntryRadius (cleanCovarianceRadius n K u) V E) ω) (what ω) ≤
      quadraticRisk (sourceThresholdCovariance (X + e)
        (2 * noisyEntryRadius (cleanCovarianceRadius n K u) V E) ω) w + τ) :
    μ.real {ω | ¬ (0 ≤ quadraticRisk Sigma (what ω) - quadraticRisk Sigma wstar ∧
      quadraticRisk Sigma (what ω) - quadraticRisk Sigma wstar ≤
        2 * R ^ 2 * noisyCovarianceRadius n K u V E q m + τ)} ≤
      2 * ((p : ℝ) ^ 2 + p) * exp (-u) + β := by
  have hε : 0 ≤ noisyCovarianceRadius n K u V E q m := by
    have hd := noisyEntryRadius_nonneg (V := V) (cleanCovarianceRadius_nonneg (n := n) hK hu) hE
    unfold noisyCovarianceRadius
    positivity
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | noisyCovarianceRadius n K u V E q m <
      ‖sourceThresholdCovariance (X + e)
        (2 * noisyEntryRadius (cleanCovarianceRadius n K u) V E) ω - Sigma‖}) ?_)
    (noisy_threshold_covariance_confidence hn X e Sigma hXm hem hInd hK hPsi hmean hcov
      hu hV hE hdiag herr hq0 hq1 hm0 hm)
  intro ω hω
  by_contra hbad
  exact hω (approximate_minimizer_excess (le_of_not_gt hbad) hε hR
    (hF _ (hhat ω)) (hF _ hstar) (hopt ω wstar hstar) (htrue _ (hhat ω)))

end PoetFormal
