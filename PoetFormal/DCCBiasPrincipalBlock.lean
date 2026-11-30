import PoetFormal.DCCBiasRefitProbability
import PoetFormal.DCCMixedForecast

/-! The fitted residual block in equations (2.7), (3.13), and (3.14)
commutes with restricting to a set of coordinates. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

variable {d k p q : ℕ}

def MarginalGarchInputs.onCoordinates (g : MarginalGarchInputs d p q) (select : Fin k → Fin d) :
    MarginalGarchInputs k p q :=
  ⟨g.intercept ∘ select, fun i => g.arch i ∘ select, fun i => g.garch i ∘ select,
    fun t => g.data t ∘ select, fun t => g.variance t ∘ select⟩

theorem standardizedResidualTarget_submatrix (g : MarginalGarchInputs d p q)
    (select : Fin k ↪ Fin d) (n : ℕ) (c rate : ℝ) :
    (standardizedResidualTarget g n c rate).submatrix select select =
      standardizedResidualTarget (g.onCoordinates select) n c rate := by
  have h (i j : Fin k) : standardizedShockTarget (g.onCoordinates select) n i j =
      standardizedShockTarget g n (select i) (select j) := by
    rw [standardizedShockTarget_entry,standardizedShockTarget_entry]
    rfl
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.submatrix_apply,standardizedResidualTarget_diagonal,h]
  · have hsel : select i ≠ select j := fun he => hij (select.injective he)
    simp only [Matrix.submatrix_apply,standardizedResidualTarget,thresholdedResidualTarget,
      offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij,ite_eq_right hsel,residualThresholdLevels,h]
    rfl

private def DCCInputs.onCoordinates (fit : DCCInputs d) (select : Fin k → Fin d) : DCCInputs k :=
  ⟨fit.a,fit.b,fit.target.submatrix select select,fun t => fit.shock t ∘ select,
    fit.initial.submatrix select select⟩

private theorem rawState_submatrix (fit : DCCInputs d) (select : Fin k → Fin d) (t : ℕ) :
    (rawState fit t).submatrix select select = rawState (fit.onCoordinates select) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i j
    have h := congrFun (congrFun ih i) j
    simp only [DCCInputs.onCoordinates,Matrix.submatrix_apply] at h
    simp only [rawState,DCCInputs.onCoordinates,Matrix.submatrix_apply,Matrix.add_apply,
      Matrix.smul_apply,Matrix.vecMulVec_apply,Function.comp_apply,h]

theorem dccBlockFromGarch_residual_covariance_submatrix (g : MarginalGarchInputs d p q)
    (select : Fin k ↪ Fin d) (a b c rate : ℝ) (init : Matrix (Fin d) (Fin d) ℝ) (n t : ℕ) :
    ((dccBlockFromGarch g a b (standardizedResidualTarget g n c rate) init).covariance t).submatrix select select =
      (dccBlockFromGarch (g.onCoordinates select) a b (standardizedResidualTarget (g.onCoordinates select) n c rate)
        (init.submatrix select select)).covariance t := by
  let fit := dccBlockFromGarch g a b (standardizedResidualTarget g n c rate) init
  let small := dccBlockFromGarch (g.onCoordinates select) a b
    (standardizedResidualTarget (g.onCoordinates select) n c rate) (init.submatrix select select)
  have hFit : fit.inputs.onCoordinates select = small.inputs := by
    dsimp only [fit,small,dccBlockFromGarch,DCCInputs.onCoordinates]
    rw [standardizedResidualTarget_submatrix]
    rfl
  have hRaw := rawState_submatrix fit.inputs (select : Fin k → Fin d) t
  rw [hFit] at hRaw
  change (fit.covariance t).submatrix select select = small.covariance t
  ext i j
  have h (u v : Fin k) : rawState fit.inputs t (select u) (select v) = rawState small.inputs t u v :=
    congrFun (congrFun hRaw u) v
  have hd (u : Fin k) : fit.stdev t (select u) = small.stdev t u := rfl
  simp only [DCCVolatilityBlock.covariance,conditionalCovariance,diagonalScale,
    Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,h,hd]

private theorem factorProduct_apply_zero_of_row {r : ℕ}
    (L : Matrix (Fin d) (Fin r) ℝ) (F : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin d) (h : ∀ u, L i u = 0) : (L*F*Lᵀ) i j = 0 := by
  have hLF (u : Fin r) : (L*F) i u = 0 := by simp [Matrix.mul_apply,h]
  simp [Matrix.mul_apply,hLF]

theorem epoetCovariance_submatrix_eq_residual {r s : ℕ} (select : Fin k ↪ Fin d)
    (A : Matrix (Fin d) (Fin r) ℝ) (B : Matrix (Fin d) (Fin s) ℝ)
    (X : Matrix (Fin r) (Fin r) ℝ) (F : Matrix (Fin s) (Fin s) ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i u, A (select i) u = 0) (hB : ∀ i u, B (select i) u = 0) :
    (epoetCovariance A B X F E).submatrix select select = E.submatrix select select := by
  ext i j
  simp only [epoetCovariance,Matrix.submatrix_apply,Matrix.add_apply,
    factorProduct_apply_zero_of_row A X _ _ (hA i),factorProduct_apply_zero_of_row B F _ _ (hB i),zero_add]

set_option maxHeartbeats 600000 in
/-- The two-coordinate error survives arbitrary growing dimensions. The
estimated factor contribution can be arbitrary away from the selected block. -/
theorem biasDccRefit_large_matrix_error_probability_tendsto_one
    (d : ℕ → ℕ) (select : ∀ n, Fin 2 ↪ Fin (d n))
    (g : ∀ n, SeedPath 3 → MarginalGarchInputs (d n) 1 1)
    (a b C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ)
    (initial : ∀ n, SeedPath 3 → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (factor truth : ∀ n, SeedPath 3 → ℕ → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    {B Cmax : ℝ} (hB₀ : 0 ≤ B) (hB₁ : B < 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3)
    (hGarch : ∀ n ω, (g n ω).onCoordinates (select n) = biasGarchInput ω)
    (hFactor : ∀ n ω t, (factor n ω t).submatrix (select n) (select n) = 0)
    (hTruth : ∀ n ω t, (truth n ω t).submatrix (select n) (select n) = biasTrueCovariance t ω) :
    Tendsto (fun (n : ℕ) => biasPathLaw.real {ω | ∃ t : ℕ, 0 < t ∧ t ≤ n+1 ∧
      (1/4000 : ℝ) ≤ ‖factor n ω t +
        (dccBlockFromGarch (g n ω) (a n ω) (b n ω)
          (standardizedResidualTarget (g n ω) n (C n ω) (rate n)) (initial n ω)).covariance t -
        truth n ω t‖}) atTop (𝓝 1) := by
  let J n ω := (initial n ω).submatrix (select n) (select n)
  have hSmallFit (n : ℕ) (ω : SeedPath 3) :
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖J n ω‖ ≤ 3 := by
    obtain ⟨ha,hb,hAB,hB,hI⟩ := hFit n ω
    exact ⟨ha,hb,hAB,hB,(principalBlock_opNorm_le (select n) (select n).injective _).trans hI⟩
  have hSmall := biasDccRefit_error_at_some_sample_time_probability_tendsto_one
    a b C J rate hB₀ hB₁ hr hRate hC hSmallFit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hSmall tendsto_const_nhds ?_
    (fun _ => measureReal_le_one)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨t,ht,ht',hGap⟩
  refine ⟨t,ht,ht',?_⟩
  let E := (dccBlockFromGarch (g n ω) (a n ω) (b n ω)
    (standardizedResidualTarget (g n ω) n (C n ω) (rate n)) (initial n ω)).covariance t
  let U := (biasRefittedResidualBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (J n ω)).covariance t
  have hE : E.submatrix (select n) (select n) = U := by
    dsimp only [E,U]
    rw [dccBlockFromGarch_residual_covariance_submatrix,hGarch]
    rfl
  let D := factor n ω t + E - truth n ω t
  have hD : D.submatrix (select n) (select n) = U-biasTrueCovariance t ω := by
    change (factor n ω t).submatrix (select n) (select n) + E.submatrix (select n) (select n) -
      (truth n ω t).submatrix (select n) (select n) = U-biasTrueCovariance t ω
    rw [hE,hFactor,hTruth,zero_add]
  have hNorm := principalBlock_opNorm_le (select n) (select n).injective D
  rw [hD] at hNorm
  exact hGap.trans hNorm

end
end PoetFormal.DCC
