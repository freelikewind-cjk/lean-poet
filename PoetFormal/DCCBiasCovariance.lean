import PoetFormal.DCCBiasPath
import PoetFormal.DCCGarchInputs

/-! The bias construction satisfies the original DCC conditional moments
given the innovations' own past, with constant marginal variance. -/

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator MeasureTheory

namespace PoetFormal.DCC

noncomputable section

abbrev biasShockPast (t : ℤ) : MeasurableSpace (SeedPath 3) :=
  Mixing.pastSigma biasShockPath (t-1)

theorem biasShock_seedPast_measurable (t s : ℤ) (hs : s < t) :
    Measurable[seedPast 3 t] (biasShockPath s) := by
  have he : Measurable[seedPast 3 t] (fun ω : SeedPath 3 => ω s) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le s (le_iSup_of_le (show s ∈ Set.Iic (t-1) from (by change s ≤ t-1; omega)) le_rfl)
  have hp : Measurable[seedPast 3 t] (fun ω : SeedPath 3 => (copyPath s ω,ω s)) :=
    (copyPath_measurable_past (t-1) s (by omega)).prodMk he
  change Measurable[seedPast 3 t] (fun ω : SeedPath 3 =>
    biasInnovation (copyPath s ω 0) ((ω s).2.2 1) ((ω s).2.2 2))
  exact (measurable_of_countable (fun u : SignState 3 × CopySeed 3 =>
    biasInnovation (u.1 0) (u.2.2.2 1) (u.2.2.2 2))).comp hp

theorem biasShockPast_le (t : ℤ) : biasShockPast t ≤ seedPast 3 t := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  exact (biasShock_seedPast_measurable t s (by change s ≤ t-1 at hs; omega)).comap_le

theorem biasShock_condMean (t : ℤ) (i : Fin 2) :
    biasPathLaw[(fun ω => biasShockPath t ω i) | biasShockPast t] =ᵐ[biasPathLaw] fun _ => (0 : ℝ) := by
  have ht := condExp_condExp_of_le (μ := biasPathLaw) (f := fun ω => biasShockPath t ω i)
    (biasShockPast_le t) (seedPast_le 3 t)
  exact ht.symm.trans
    ((condExp_congr_ae (biasShockPath_condMean_seedPast t i)).trans (by simp))

def biasStepCovariance (S : Matrix (Fin 2) (Fin 2) ℝ) (lag : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  conditionalCovariance (fun _ => 1) ((17/24 : ℝ) • S + (7/24 : ℝ) • Matrix.vecMulVec lag lag)

def biasTrueCovariance (t : ℤ) (ω : SeedPath 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  biasStepCovariance (biasDccTarget (1/8)) (biasShockPath (t-1) ω)

theorem biasTrueCovariance_apply (t : ℤ) (ω : SeedPath 3) (i j : Fin 2) :
    biasTrueCovariance t ω i j = if i=j then 1 else
      (7/25)*(10625/32256+(175/576)*biasState (t-1) ω) := by
  let h := copyPath (t-1) ω 0
  let u := (ω (t-1)).2.2 1
  let sw := (ω (t-1)).2.2 2
  change biasDccCorrelation (1/8) h u sw i j =
    if i=j then 1 else (7/25)*(10625/32256+(175/576)*biasSign h)
  have hCross := biasDccCorrelation_cross (1/8) h u sw
  fin_cases i <;> fin_cases j <;> norm_num [biasDccCorrelation_diagonal]
  · rw [hCross.1]
    ring
  · rw [hCross.2]
    ring

private theorem biasState_measurable_shockPast (t : ℤ) :
    Measurable[biasShockPast t] (biasState (t-1)) := by
  have h : Measurable[biasShockPast t] (biasShockPath (t-1)) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le (t-1) (le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl)
  have he : biasState (t-1) = fun ω =>
      (25/7)* (biasShockPath (t-1) ω 0*biasShockPath (t-1) ω 1) := by
    ext ω
    rw [biasShockPath,biasInnovation_cross]
    change biasSign _ = _
    ring
  rw [he]
  exact measurable_const.mul (((measurable_pi_apply 0).comp h).mul ((measurable_pi_apply 1).comp h))

theorem biasTrueCovariance_measurable_past (t : ℤ) (i j : Fin 2) :
    Measurable[biasShockPast t] (fun ω => biasTrueCovariance t ω i j) := by
  simp_rw [biasTrueCovariance_apply]
  by_cases h : i=j
  · simpa only [ite_eq_left h] using (measurable_const : Measurable[biasShockPast t] (fun _ => (1 : ℝ)))
  · simp only [ite_eq_right h]
    exact measurable_const.mul (measurable_const.add (measurable_const.mul (biasState_measurable_shockPast t)))

theorem biasShock_condSecond_seedPast (t : ℤ) (i j : Fin 2) :
    biasPathLaw[(fun ω => biasShockPath t ω i*biasShockPath t ω j) | seedPast 3 t]
      =ᵐ[biasPathLaw] fun ω => biasTrueCovariance t ω i j := by
  have h0 := biasShock_diagonal_condSecond t 0
  have h1 := biasShock_diagonal_condSecond t 1
  have h01 := biasShock_cross_condSecond t
  have h10 : biasPathLaw[(fun ω => biasShockPath t ω 1*biasShockPath t ω 0) | seedPast 3 t]
      =ᵐ[biasPathLaw] fun ω => (7/25)*(10625/32256+(175/576)*biasState (t-1) ω) := by
    simpa only [mul_comm (biasShockPath t _ 1) (biasShockPath t _ 0)] using h01
  fin_cases i <;> fin_cases j <;>
    first
    | simpa [biasTrueCovariance_apply] using h0
    | simpa [biasTrueCovariance_apply] using h01
    | simpa [biasTrueCovariance_apply] using h10
    | simpa [biasTrueCovariance_apply] using h1

/-- The true recursion is the covariance given the process's own past.
The separate zero conditional mean makes the product moment a covariance. -/
theorem biasShock_condCovariance (t : ℤ) (i j : Fin 2) :
    biasPathLaw[(fun ω => biasShockPath t ω i*biasShockPath t ω j) | biasShockPast t]
      =ᵐ[biasPathLaw] fun ω => biasTrueCovariance t ω i j := by
  have hle := biasShockPast_le t
  have hs := seedPast_le 3 t
  have h := biasShock_condSecond_seedPast t i j
  have hI : Integrable (fun ω => biasTrueCovariance t ω i j) biasPathLaw := integrable_condExp.congr h
  have ht := condExp_condExp_of_le (μ := biasPathLaw)
    (f := fun ω => biasShockPath t ω i*biasShockPath t ω j) hle hs
  refine ht.symm.trans ((condExp_congr_ae h).trans ?_)
  rw [condExp_of_stronglyMeasurable (hle.trans hs) (biasTrueCovariance_measurable_past t i j).stronglyMeasurable hI]

def biasPopulationTarget (t : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∫ ω, biasShockPath t ω i*biasShockPath t ω j ∂biasPathLaw

theorem biasPopulationTarget_eq (t : ℤ) : biasPopulationTarget t = biasDccTarget (425/3208) := by
  have hDiag (i : Fin 2) : (∫ ω, biasShockPath t ω i*biasShockPath t ω i ∂biasPathLaw) = 1 := by
    have h := integral_congr_ae (biasShock_diagonal_condSecond t i)
    rw [integral_condExp (seedPast_le 3 t),integral_const] at h
    simpa using h
  ext i j
  simp only [biasPopulationTarget,Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · simpa [biasDccTarget] using hDiag 0
  · simpa [biasDccTarget] using biasShock_cross_mean t
  · change (∫ ω, biasShockPath t ω 1*biasShockPath t ω 0 ∂biasPathLaw) = 425/3208
    simp_rw [mul_comm (biasShockPath t _ 1)]
    exact biasShock_cross_mean t
  · simpa [biasDccTarget] using hDiag 1

theorem biasPopulationTarget_offDiagonal_bias (t : ℤ) :
    biasPopulationTarget t 0 1-biasDccTarget (1/8) 0 1 = 3/401 := by
  rw [biasPopulationTarget_eq]
  norm_num [biasDccTarget]

/-- Even the population limit of uncentered targeting yields a nonzero
forecast error with the true DCC coefficients and the true marginal variance. -/
theorem biasPopulationForecast_opNorm_lower (t : ℤ) (ω : SeedPath 3) :
    (425/76992 : ℝ) ≤
      ‖biasStepCovariance (biasPopulationTarget t) (biasShockPath (t-1) ω)-biasTrueCovariance t ω‖ := by
  rw [biasPopulationTarget_eq]
  exact biasDccOracleForecast_opNorm_lower _ _ _

def biasGarchInput (ω : SeedPath 3) : MarginalGarchInputs 2 1 1 :=
  ⟨fun _ => 3/4,fun _ _ => 0,fun _ _ => 1/4,fun t => biasShockPath t ω,fun _ _ => 1⟩

theorem biasGarchInput_recursion (ω : SeedPath 3) (t : ℤ) : (biasGarchInput ω).HasRecursion t := by
  intro i
  norm_num [biasGarchInput,Fin.sum_univ_one]

theorem biasGarchInput_standardized (ω : SeedPath 3) (t : ℤ) :
    standardizedMarginalShock (biasGarchInput ω) t = biasShockPath t ω := by
  ext i
  norm_num [standardizedMarginalShock,MarginalGarchInputs.stdev,biasGarchInput]

end
end PoetFormal.DCC
