import PoetFormal.DynamicMatrixFactorPaperFormula
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Moment and strong-signal bridges for the covariance formulas of Yu et al. -/

open MeasureTheory Filter
open scoped BigOperators Topology Matrix

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

def innovationSecondMoment (s t : Fin 4) : ℝ := if t = s then innovationVariance s else 0

def stationarySecondMoment (s t : Fin 4) : ℝ := if t = s then stationaryVariance s else 0

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Second moment update of the four scalar recursions. -/
theorem secondMoment_diagonal_recursion
    (previous current innovation : Fin 4 → Ω → ℝ)
    (hrec : ∀ i, current i =ᵐ[μ] fun ω =>
      autoregression i * previous i ω + innovation i ω)
    (hcross : ∀ s t, (∫ ω, previous s ω * innovation t ω ∂μ) = 0)
    (hinnovation : ∀ s t, (∫ ω, innovation s ω * innovation t ω ∂μ) =
      innovationSecondMoment s t)
    (hprev : ∀ s t, Integrable (fun ω => previous s ω * previous t ω) μ)
    (hmix : ∀ s t, Integrable (fun ω => previous s ω * innovation t ω) μ)
    (hnoise : ∀ s t, Integrable (fun ω => innovation s ω * innovation t ω) μ) :
    ∀ s t, (∫ ω, current s ω * current t ω ∂μ) =
      (autoregression s * autoregression t) * (∫ ω, previous s ω * previous t ω ∂μ) +
        innovationSecondMoment s t := by
  intro s t
  let A := fun ω => (autoregression s * autoregression t) * (previous s ω * previous t ω)
  let B := fun ω => autoregression s * (previous s ω * innovation t ω)
  let C := fun ω => autoregression t * (previous t ω * innovation s ω)
  let D := fun ω => innovation s ω * innovation t ω
  have hA : Integrable A μ := (hprev s t).const_mul _
  have hB : Integrable B μ := (hmix s t).const_mul _
  have hC : Integrable C μ := (hmix t s).const_mul _
  have hD : Integrable D μ := hnoise s t
  have hprod : (fun ω => current s ω * current t ω) =ᵐ[μ]
      fun ω => A ω + B ω + C ω + D ω := by
    filter_upwards [hrec s, hrec t] with ω hs ht
    rw [hs, ht]
    simp only [A, B, C, D]
    ring
  rw [integral_congr_ae hprod]
  change (∫ ω, (A + B + C + D) ω ∂μ) = _
  rw [integral_add' ((hA.add hB).add hC) hD, integral_add' (hA.add hB) hC,
    integral_add' hA hB]
  simp only [A, B, C, D, integral_const_mul, hcross, hinnovation, mul_zero, add_zero]

/-- Stationarity and innovation orthogonality identify every second moment. -/
theorem secondMoment_of_stationary_diagonal_recursion
    (previous current innovation : Fin 4 → Ω → ℝ)
    (hrec : ∀ i, current i =ᵐ[μ] fun ω =>
      autoregression i * previous i ω + innovation i ω)
    (hstat : ∀ s t, (∫ ω, current s ω * current t ω ∂μ) =
      ∫ ω, previous s ω * previous t ω ∂μ)
    (hcross : ∀ s t, (∫ ω, previous s ω * innovation t ω ∂μ) = 0)
    (hinnovation : ∀ s t, (∫ ω, innovation s ω * innovation t ω ∂μ) =
      innovationSecondMoment s t)
    (hprev : ∀ s t, Integrable (fun ω => previous s ω * previous t ω) μ)
    (hmix : ∀ s t, Integrable (fun ω => previous s ω * innovation t ω) μ)
    (hnoise : ∀ s t, Integrable (fun ω => innovation s ω * innovation t ω) μ) :
    ∀ s t, (∫ ω, previous s ω * previous t ω ∂μ) = stationarySecondMoment s t := by
  intro s t
  have h := (secondMoment_diagonal_recursion μ previous current innovation hrec
    hcross hinnovation hprev hmix hnoise s t).symm.trans (hstat s t)
  have hden : 1 - autoregression s * autoregression t ≠ 0 := by
    fin_cases s <;> fin_cases t <;> norm_num [autoregression]
  have hsolve : (∫ ω, previous s ω * previous t ω ∂μ) =
      innovationSecondMoment s t / (1 - autoregression s * autoregression t) := by
    apply (eq_div_iff hden).mpr
    linear_combination -h
  rw [hsolve]
  by_cases heq : t = s
  · subst t
    simp [innovationSecondMoment, stationarySecondMoment, stationaryVariance, pow_two]
  · simp [innovationSecondMoment, stationarySecondMoment, heq]

theorem stationarySecondMoment_fixedPoint (s t : Fin 4) :
    (autoregression s * autoregression t) * stationarySecondMoment s t +
      innovationSecondMoment s t = stationarySecondMoment s t := by
  by_cases h : t = s
  · subst t
    fin_cases s <;> norm_num [stationarySecondMoment, stationaryVariance,
      innovationSecondMoment, innovationVariance, autoregression]
  · simp [stationarySecondMoment, innovationSecondMoment, h]

/-- Bochner expectation of the paper's two score blocks with a diagonal
response weight. This gives E[W Wᵀ] with response = 1, and E[W Σ Wᵀ]
with response = the actual diagonal innovation covariance. -/
theorem paperGram_eq_integral (leftLag rightLag : Bool) (response : Fin 4 → ℝ)
    (x : Fin 4 → Ω → ℝ)
    (hi : ∀ s t, Integrable (fun ω => x s ω * x t ω) μ)
    (hv : ∀ s t, (∫ ω, x s ω * x t ω ∂μ) = stationarySecondMoment s t)
    (i j : Fin 8) :
    (∫ ω, ∑ r, response r *
        (paperRegressor leftLag rightLag (fun s => x s ω) i r *
         paperRegressor leftLag rightLag (fun s => x s ω) j r) ∂μ) =
      paperGram leftLag rightLag response i j := by
  let c := fun r s t => response r *
    paperScoreCoefficient leftLag rightLag i r s *
    paperScoreCoefficient leftLag rightLag j r t
  have hterm r s t : Integrable (fun ω => c r s t * (x s ω * x t ω)) μ :=
    (hi s t).const_mul _
  have hrewrite (ω : Ω) (r : Fin 4) :
      response r *
        (paperRegressor leftLag rightLag (fun s => x s ω) i r *
         paperRegressor leftLag rightLag (fun s => x s ω) j r) =
      ∑ s, ∑ t, c r s t * (x s ω * x t ω) := by
    simp only [paperRegressor_eq_sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    unfold c
    ring
  simp_rw [hrewrite]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _
    (fun s _ => integrable_finsetSum _ (fun t _ => hterm r s t)))]
  unfold paperGram
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => hterm r s t))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ (fun t _ => hterm r s t)]
  simp_rw [integral_const_mul, hv, stationarySecondMoment, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold c
  ring

/-- The expectation appearing in the paper, without substituting population
moments for the random factor in either score block. -/
def paperExpectedGram (leftLag rightLag : Bool) (response : Fin 4 → ℝ)
    (x : Fin 4 → Ω → ℝ) : Matrix (Fin 8) (Fin 8) ℝ := fun i j =>
  ∫ ω, ∑ r, response r * (paperRegressor leftLag rightLag (fun s => x s ω) i r *
    paperRegressor leftLag rightLag (fun s => x s ω) j r) ∂μ

def paperExpectedSandwich (leftLag rightLag : Bool) (x : Fin 4 → Ω → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  let H := paperExpectedGram μ leftLag rightLag (fun _ => 1) x +
    Matrix.vecMulVec normalizationGradient normalizationGradient
  H⁻¹ * paperExpectedGram μ leftLag rightLag innovationVariance x * H⁻¹

theorem paperExpectedSandwich_eq (leftLag rightLag : Bool) (x : Fin 4 → Ω → ℝ)
    (hi : ∀ s t, Integrable (fun ω => x s ω * x t ω) μ)
    (hv : ∀ s t, (∫ ω, x s ω * x t ω ∂μ) = stationarySecondMoment s t) :
    paperExpectedSandwich μ leftLag rightLag x = paperSandwich leftLag rightLag := by
  have h (response : Fin 4 → ℝ) : paperExpectedGram μ leftLag rightLag response x =
      paperGram leftLag rightLag response := by
    ext i j
    exact paperGram_eq_integral μ leftLag rightLag response x hi hv i j
  simp only [paperExpectedSandwich, paperSandwich, paperHessian, h]

/-- Failure of the ordering for the covariance formulas as expectations.
The hypotheses give the stationary second moments of the four AR coordinates. -/
theorem paperRemark8_expected_order_false (x : Fin 4 → Ω → ℝ)
    (hi : ∀ s t, Integrable (fun ω => x s ω * x t ω) μ)
    (hv : ∀ s t, (∫ ω, x s ω * x t ω ∂μ) = stationarySecondMoment s t)
    (appendixConvention : Bool) :
    ¬ (paperExpectedSandwich μ true appendixConvention x -
        paperExpectedSandwich μ false false x).PosSemidef := by
  rw [paperExpectedSandwich_eq μ _ _ x hi hv, paperExpectedSandwich_eq μ _ _ x hi hv]
  exact paperRemark8_covariance_order_false appendixConvention

end Moment

/-- At d₁ = d₂ = λ = T and σ = 1, the stronger of the two
paper signal-to-noise conditions holds. -/
theorem strong_signal_example :
    Tendsto (fun T : ℕ => ((T : ℝ) ^ (1/4 : ℝ) + Real.sqrt T) / T) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3/4 by norm_num)).comp hn
  have h₂ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp hn
  have h : Tendsto (fun T : ℕ => (T : ℝ) ^ (-(3/4 : ℝ)) +
      (T : ℝ) ^ (-(1/2 : ℝ))) atTop (𝓝 0) := by simpa using h₁.add h₂
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  have hpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  rw [add_div, Real.sqrt_eq_rpow, ← Real.rpow_sub_one hpos.ne', ← Real.rpow_sub_one hpos.ne']
  norm_num

end

end PoetFormal.DynamicMatrixFactor
