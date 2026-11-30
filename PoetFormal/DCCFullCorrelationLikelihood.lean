import PoetFormal.DCCExtractedResidualRefit
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The correlation part of the Gaussian quasi-likelihood, with the
observation-only term from equation (3.9) omitted. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def gaussianCorrelationLoss (R : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  Real.log R.det + z ⬝ᵥ (R⁻¹ *ᵥ z)

theorem pairGaussianCorrelationLoss_eq_full (r : ℝ) (x : Fin 2 → ℝ) (hr : 0 < 1 - r ^ 2) :
    pairGaussianCorrelationLoss r (x 0) (x 1) = gaussianCorrelationLoss (biasDccTarget r) x :=
  pairGaussianCorrelationLoss_eq_matrix r x hr

/-- Conditional covariance of the remaining standardized shocks after the
selected coordinates are given. -/
def correlationSchurComplement (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) :
    Matrix κ κ ℝ :=
  D - Bᵀ * A⁻¹ * B

def correlationConditionalShock (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : κ → ℝ :=
  y - Bᵀ *ᵥ (A⁻¹ *ᵥ x)

private theorem correlationDet_schur (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (D : Matrix κ κ ℝ) (hA : IsUnit A.det) :
    (Matrix.fromBlocks A B Bᵀ D).det = A.det * (correlationSchurComplement A B D).det := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  rfl

/-- The full likelihood is the selected principal-block likelihood plus
the conditional likelihood of the remaining coordinates. -/
theorem gaussianCorrelationLoss_schur (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (D : Matrix κ κ ℝ) (x : ι → ℝ) (y : κ → ℝ) (hsym : Aᵀ = A)
    (hA : 0 < A.det) (hS : 0 < (correlationSchurComplement A B D).det) :
    gaussianCorrelationLoss (Matrix.fromBlocks A B Bᵀ D) (Sum.elim x y) =
      gaussianCorrelationLoss A x + gaussianCorrelationLoss (correlationSchurComplement A B D)
        (correlationConditionalShock A B x y) := by
  let S := correlationSchurComplement A B D
  let R := Matrix.fromBlocks A B Bᵀ D
  let e := correlationConditionalShock A B x y
  let u := S⁻¹ *ᵥ e
  let v := A⁻¹ *ᵥ (x - B *ᵥ u)
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
  have huS : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.ne'
  have hdet : R.det = A.det * S.det := correlationDet_schur A B D huA
  have huR : IsUnit R.det := hdet ▸ huA.mul huS
  have hTop : A *ᵥ v + B *ᵥ u = x := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huA, Matrix.one_mulVec, sub_add_cancel]
  have hBottom : Bᵀ *ᵥ v + D *ᵥ u = y := by
    have hSu : S *ᵥ u = e := by
      unfold u
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huS, Matrix.one_mulVec]
    calc
      _ = Bᵀ *ᵥ (A⁻¹ *ᵥ x) + S *ᵥ u := by
        simp only [v, S, correlationSchurComplement, Matrix.mulVec_sub, Matrix.sub_mulVec,
          ← Matrix.mulVec_mulVec]
        abel
      _ = y := by rw [hSu]; exact add_sub_cancel _ _
  have hSolve : R *ᵥ Sum.elim v u = Sum.elim x y := by
    simp [R, Matrix.fromBlocks_mulVec, hTop, hBottom]
  have hInv : R⁻¹ *ᵥ Sum.elim x y = Sum.elim v u := by
    rw [← hSolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huR, Matrix.one_mulVec]
  have hInvSym : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hCross : x ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ u)) = (Bᵀ *ᵥ (A⁻¹ *ᵥ x)) ⬝ᵥ u := by
    calc
      _ = (B *ᵥ u) ⬝ᵥ (A⁻¹ *ᵥ x) := by
        conv_lhs => rw [← hInvSym]
        exact Matrix.dotProduct_transpose_mulVec A⁻¹ x (B *ᵥ u)
      _ = (A⁻¹ *ᵥ x) ⬝ᵥ (B *ᵥ u) := dotProduct_comm _ _
      _ = u ⬝ᵥ (Bᵀ *ᵥ (A⁻¹ *ᵥ x)) :=
        (Matrix.dotProduct_transpose_mulVec B u (A⁻¹ *ᵥ x)).symm
      _ = _ := dotProduct_comm _ _
  have hQuad :
      (Sum.elim x y) ⬝ᵥ (R⁻¹ *ᵥ Sum.elim x y) = x ⬝ᵥ (A⁻¹ *ᵥ x) + e ⬝ᵥ u := by
    rw [hInv]
    have hSplit : (Sum.elim x y) ⬝ᵥ (Sum.elim v u) = x ⬝ᵥ v + y ⬝ᵥ u := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hSplit]
    simp only [v, e, correlationConditionalShock, Matrix.mulVec_sub, dotProduct_sub,
      sub_dotProduct, hCross]
    ring
  change Real.log R.det + (Sum.elim x y) ⬝ᵥ (R⁻¹ *ᵥ Sum.elim x y) =
    gaussianCorrelationLoss A x + gaussianCorrelationLoss S e
  rw [hdet, Real.log_mul hA.ne' hS.ne', hQuad]
  unfold gaussianCorrelationLoss u
  ring

/-- For an admissible positive definite full correlation matrix, the
conditions needed for the likelihood decomposition follow automatically. -/
theorem gaussianCorrelationLoss_schur_of_posDef (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (D : Matrix κ κ ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hR : (Matrix.fromBlocks A B Bᵀ D).PosDef) :
    gaussianCorrelationLoss (Matrix.fromBlocks A B Bᵀ D) (Sum.elim x y) =
      gaussianCorrelationLoss A x + gaussianCorrelationLoss (correlationSchurComplement A B D)
        (correlationConditionalShock A B x y) := by
  have hA : A.PosDef := hR.submatrix (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ κ))
  have hSym : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hDet := correlationDet_schur A B D (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hRDet : 0 < A.det * (correlationSchurComplement A B D).det := hDet ▸ hR.det_pos
  exact gaussianCorrelationLoss_schur A B D x y hSym hA.det_pos (pos_of_mul_pos_right hRDet hA.det_pos.le)

def gaussianCorrelationSampleLoss {n : ℕ} (R : Fin n → Matrix ι ι ℝ)
    (z : Fin n → ι → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t, gaussianCorrelationLoss (R t) (z t)

/-- The exact conditional contribution, averaged over the same dates as the
principal-block criterion. -/
theorem gaussianCorrelationSampleLoss_schur {n : ℕ}
    (A : Fin n → Matrix ι ι ℝ) (B : Fin n → Matrix ι κ ℝ) (D : Fin n → Matrix κ κ ℝ)
    (x : Fin n → ι → ℝ) (y : Fin n → κ → ℝ)
    (hsym : ∀ t, (A t)ᵀ = A t) (hA : ∀ t, 0 < (A t).det)
    (hS : ∀ t, 0 < (correlationSchurComplement (A t) (B t) (D t)).det) :
    gaussianCorrelationSampleLoss (fun t => Matrix.fromBlocks (A t) (B t) (B t)ᵀ (D t))
      (fun t => Sum.elim (x t) (y t)) =
      gaussianCorrelationSampleLoss A x +
        gaussianCorrelationSampleLoss (fun t => correlationSchurComplement (A t) (B t) (D t))
          (fun t => correlationConditionalShock (A t) (B t) (x t) (y t)) := by
  unfold gaussianCorrelationSampleLoss
  simp_rw [gaussianCorrelationLoss_schur _ _ _ _ _ (hsym _) (hA _) (hS _),
    Finset.sum_add_distrib, mul_add]

/-- To transfer the pair's separation from a benchmark to full refitting,
only the one-sided variation of the conditional criterion is required. -/
theorem fullCorrelation_minimizer_excludes_of_conditional_gap
    {P : Type*} (pairLoss conditionalLoss : P → ℝ) (fit benchmark : P) (excluded : P → Prop)
    {separation remainder : ℝ} (hrem : remainder < separation)
    (hPair : ∀ p, excluded p → separation ≤ pairLoss p - pairLoss benchmark)
    (hConditional : ∀ p, excluded p → conditionalLoss benchmark - conditionalLoss p ≤ remainder)
    (hFit : pairLoss fit + conditionalLoss fit ≤ pairLoss benchmark + conditionalLoss benchmark) :
    ¬ excluded fit := by
  intro he
  linarith [hPair fit he, hConditional fit he]

/-- The two-coordinate fit has a population gap of `1/250000`.
The full fit still excludes low effective weights if the conditional
part cannot offset this gap. -/
theorem fullCorrelation_low_weight_tail_of_population_control
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L G : ℕ → Ω → CorrelationQmlParam → ℝ) (select : ℕ → Ω → CorrelationQmlParam)
    (hFit : ∀ n ω, L n ω (select n ω) + G n ω (select n ω) ≤
      L n ω biasPopulationBenchmarkParam + G n ω biasPopulationBenchmarkParam)
    (hPop : Tendsto (fun n => μ.real {ω |
      (¬ ∃ p : CorrelationQmlParam, ∀ q, L n ω p ≤ L n ω q) ∨
      ∃ p, (1/1000000 : ℝ) ≤ |L n ω p - biasCorrelationPopulationRisk p|}) atTop (𝓝 0))
    (hRest : Tendsto (fun n => μ.real {ω | ∃ p : CorrelationQmlParam,
      biasCorrelationEffectiveWeight p ≤ 27/100 ∧
        (1/1000000 : ℝ) < G n ω biasPopulationBenchmarkParam - G n ω p}) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {ω | biasCorrelationEffectiveWeight (select n ω) ≤ 27/100})
      atTop (𝓝 0) := by
  have hSum := hPop.add hRest
  rw [add_zero] at hSum
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) hSum
  let D := {ω : Ω |
    (¬ ∃ p : CorrelationQmlParam, ∀ q, L n ω p ≤ L n ω q) ∨
      ∃ p, (1/1000000 : ℝ) ≤ |L n ω p - biasCorrelationPopulationRisk p|}
  let E := {ω : Ω | ∃ p : CorrelationQmlParam, biasCorrelationEffectiveWeight p ≤ 27/100 ∧
    (1/1000000 : ℝ) < G n ω biasPopulationBenchmarkParam - G n ω p}
  refine (measureReal_mono ?_ (measure_ne_top μ (D ∪ E))).trans (measureReal_union_le D E)
  intro ω hw
  by_contra hBad
  have hD : ω ∉ D := fun hd => hBad (Or.inl hd)
  have hE : ω ∉ E := fun he => hBad (Or.inr he)
  have hUniform (p : CorrelationQmlParam) :
      |L n ω p - biasCorrelationPopulationRisk p| < (1/1000000 : ℝ) :=
    lt_of_not_ge fun h => hD (Or.inr ⟨p, h⟩)
  have hPair (p : CorrelationQmlParam) (hp : biasCorrelationEffectiveWeight p ≤ 27/100) :
      (1/500000 : ℝ) ≤ L n ω p - L n ω biasPopulationBenchmarkParam := by
    linarith [biasCorrelationRisk_low_weight_gap p hp, (abs_lt.mp (hUniform p)).1,
      (abs_lt.mp (hUniform biasPopulationBenchmarkParam)).2]
  have hCond (p : CorrelationQmlParam) (hp : biasCorrelationEffectiveWeight p ≤ 27/100) :
      G n ω biasPopulationBenchmarkParam - G n ω p ≤ (1/1000000 : ℝ) :=
    le_of_not_gt fun h => hE ⟨p, hp, h⟩
  exact fullCorrelation_minimizer_excludes_of_conditional_gap (L n ω) (G n ω)
    (select n ω) biasPopulationBenchmarkParam (fun p => biasCorrelationEffectiveWeight p ≤ 27/100)
    (by norm_num) hPair hCond (hFit n ω) hw

/-- One-step residual covariance error persists for a full correlation fit
when its conditional likelihood satisfies the one-sided probabilistic bound. -/
theorem biasExtractedResidualFullRefit_terminal_risk_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw) (fit : BiasMarginalFit)
    (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n)
    (x : (n : ℕ) → Ω → Fin n → Fin 2 → ℝ) (ε : ℕ → Ω → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω) (hErr : TendstoInMeasure μ ε atTop (fun _ => 0))
    (hxy : ∀ n ω (j : Fin n) i,
      |x n ω j i - biasVaryingReturn ((j.val : ℤ)+1) (path ω) i| ≤ ε n ω)
    (C : ℕ → Ω → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0))
    (G : ℕ → Ω → CorrelationQmlParam → ℝ) (select : ℕ → Ω → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := extractedResidualCorrelationLoss (extractedResidualMarginalParameters fit (x n ω))
        (x n ω) (C n ω) (rate n)
      L (select n ω) + G n ω (select n ω) ≤
        L biasPopulationBenchmarkParam + G n ω biasPopulationBenchmarkParam)
    (hRest : Tendsto (fun n => μ.real {ω | ∃ p : CorrelationQmlParam,
      biasCorrelationEffectiveWeight p ≤ 27/100 ∧
        (1/1000000 : ℝ) < G n ω biasPopulationBenchmarkParam - G n ω p}) atTop (𝓝 0)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ μ.real {ω | (1/16000 : ℝ) ≤
      ‖(extractedResidualDccBlock (extractedResidualMarginalParameters fit (x n ω)) (x n ω)
        (C n ω) (rate n) (select n ω)).covariance (n+1) -
        biasVaryingCovariance (↑(n+1) : ℤ) (path ω)‖} := by
  let θ (n : ℕ) (ω : Ω) := extractedResidualMarginalParameters fit (x n ω)
  let L (n : ℕ) (ω : Ω) := extractedResidualCorrelationLoss (θ n ω) (x n ω) (C n ω) (rate n)
  have hθ := biasExtractedResidualMarginalDistance_tendsto_under_map μ path hLaw fit hFit x ε hε hxy hErr
  have hB := biasConsistentCorrelationSampleBudget_tendsto_under_map μ path hLaw θ hθ C rate hC hr hRate
  have hL := biasExtractedResidualLoss_uniform_population_under_map μ path hLaw θ C rate hB
    x ε hε hErr hxy hC hr hRate (η := 1/1000000) (by norm_num)
  have hW := fullCorrelation_low_weight_tail_of_population_control μ L G select hSelect hL hRest
  exact biasCorrelationHighWeight_forecast_risk_under_map μ path hLaw C rate hC hr hRate select hW _
    (biasExtractedResidualForecast_tendsto_reference_under_map μ path hLaw θ hθ x ε hε hErr hxy
      C rate hC hr hRate select)

end
end PoetFormal.DCC
