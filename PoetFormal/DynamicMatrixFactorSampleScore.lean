import PoetFormal.DynamicMatrixFactorObservation
import PoetFormal.DynamicMatrixFactorSampleObjective
import Mathlib.Topology.Instances.Matrix

/-! The population regressor at each lag and quantitative endpoint control
for the Gaussian matrix autoregression in the counterexample. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open scoped BigOperators Matrix

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

theorem gaussianFactor_mean (t : ℕ) (i : Fin 4) :
    (∫ ω, gaussianFactor t i ω ∂gaussianSeedLaw) = 0 := by
  induction t with
  | zero => exact seedMean (none, i)
  | succ t ih =>
    simp only [gaussianFactor]
    rw [integral_add (((gaussianFactor_memLp_two t i).integrable (by norm_num)).const_mul _)
      ((seed_memLp_two (some t, i)).integrable (by norm_num)), integral_const_mul, ih, seedMean]
    ring

theorem gaussianFactor_oneLag_second (t : ℕ) (i j : Fin 4) :
    (∫ ω, gaussianFactor (t+1) i ω * gaussianFactor t j ω ∂gaussianSeedLaw) =
      autoregression i * stationarySecondMoment i j := by
  let F := gaussianFactor t i
  let G := gaussianFactor t j
  let U := fun ω : GaussianSeedPath => ω (some t, i)
  have hFG : Integrable (fun ω => F ω * G ω) gaussianSeedLaw :=
    ((gaussianFactor_memLp_two t i).fun_mul (gaussianFactor_memLp_two t j) : MemLp _ 1 _).integrable le_rfl
  have hUG : Integrable (fun ω => U ω * G ω) gaussianSeedLaw :=
    ((seed_memLp_two (some t, i)).fun_mul (gaussianFactor_memLp_two t j) : MemLp _ 1 _).integrable le_rfl
  have hreg (ω : GaussianSeedPath) : gaussianFactor (t+1) i ω * gaussianFactor t j ω =
      autoregression i * (F ω * G ω) + U ω * G ω := by
    dsimp only [gaussianFactor, F, G, U]
    ring
  simp_rw [hreg]
  rw [integral_add (hFG.const_mul _) hUG, integral_const_mul]
  have ho : (∫ ω, U ω * G ω ∂gaussianSeedLaw) = 0 := by
    simpa only [F, G, U, mul_comm] using gaussianFactor_orthogonal_future t t le_rfl j i
  rw [ho, add_zero]
  congr 1
  exact gaussianFactor_second t i j

def gaussianGammaZero : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal stationaryVariance

def gaussianGammaOne : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal autoregression * gaussianGammaZero

theorem gaussianGammaZero_isUnit_det : IsUnit gaussianGammaZero.det := by
  rw [gaussianGammaZero, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (stationaryVariance_pos i).ne'

theorem gaussianGammaZero_apply (t : ℕ) (i j : Fin 4) :
    gaussianGammaZero i j = (∫ ω, gaussianFactor t i ω * gaussianFactor t j ω ∂gaussianSeedLaw) := by
  rw [gaussianFactor_second]
  simp [gaussianGammaZero, stationarySecondMoment, Matrix.diagonal, eq_comm]

theorem gaussianGammaOne_apply (t : ℕ) (i j : Fin 4) :
    gaussianGammaOne i j = (∫ ω, gaussianFactor (t+1) i ω * gaussianFactor t j ω ∂gaussianSeedLaw) := by
  rw [gaussianFactor_oneLag_second, gaussianGammaOne, gaussianGammaZero, Matrix.diagonal_mul_diagonal]
  simp [stationarySecondMoment, Matrix.diagonal, eq_comm, mul_ite]

/-- The weight on the lagged observation in the score becomes the identity at lag one. -/
theorem gaussianGammaZero_scoreWeight : gaussianGammaZero * (gaussianGammaZero⁻¹)ᵀ = 1 := by
  have hsymm : (gaussianGammaZero⁻¹)ᵀ = gaussianGammaZero⁻¹ := by simp [gaussianGammaZero, Matrix.inv_diagonal]
  rw [hsymm, Matrix.mul_nonsing_inv _ gaussianGammaZero_isUnit_det]

/-- At lag two the weight becomes the true transition, giving z₂=B x_(t−2). -/
theorem gaussianGammaOne_scoreWeight :
    gaussianGammaOne * (gaussianGammaZero⁻¹)ᵀ = Matrix.diagonal autoregression := by
  rw [gaussianGammaOne, Matrix.mul_assoc, gaussianGammaZero_scoreWeight, Matrix.mul_one]

/-- Passing from the sample score weight to the population score weight is
continuous once its lag-zero moment has the verified nonsingular limit. -/
theorem gaussianScoreWeight_tendsto {α : Type*} {l : Filter α}
    {sampleZero sampleLag : α → Matrix (Fin 4) (Fin 4) ℝ}
    {populationLag : Matrix (Fin 4) (Fin 4) ℝ}
    (hZero : Tendsto sampleZero l (𝓝 gaussianGammaZero))
    (hLag : Tendsto sampleLag l (𝓝 populationLag)) :
    Tendsto (fun k => sampleLag k * ((sampleZero k)⁻¹)ᵀ) l
      (𝓝 (populationLag * (gaussianGammaZero⁻¹)ᵀ)) := by
  have hdet := isUnit_iff_ne_zero.mp gaussianGammaZero_isUnit_det
  have hinv : ContinuousAt (Inv.inv : Matrix (Fin 4) (Fin 4) ℝ → _) gaussianGammaZero := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hT : Continuous fun A : Matrix (Fin 4) (Fin 4) ℝ => Aᵀ := by fun_prop
  exact hLag.mul (hT.continuousAt.tendsto.comp (hinv.tendsto.comp hZero))

private theorem stationaryVariance_le_sixteen (i : Fin 4) : stationaryVariance i ≤ 16 := by
  fin_cases i <;> norm_num [stationaryVariance, innovationVariance, autoregression]

private theorem autoregression_abs_le_one (i : Fin 4) : |autoregression i| ≤ 1 := by
  fin_cases i <;> norm_num [autoregression]

theorem gaussianFactor_twoTime_absProduct_le (s t : ℕ) (i j : Fin 4) :
    (∫ ω, |gaussianFactor s i ω * gaussianFactor t j ω| ∂gaussianSeedLaw) ≤ 16 := by
  let μ := gaussianSeedLaw
  let X := gaussianFactor s i
  let Y := gaussianFactor t j
  have hX := gaussianFactor_memLp_two s i
  have hY := gaussianFactor_memLp_two t j
  have hXY : Integrable (fun ω => X ω * Y ω) μ := (hX.fun_mul hY : MemLp _ 1 _).integrable le_rfl
  have hXX : Integrable (fun ω => X ω * X ω) μ := (hX.fun_mul hX : MemLp _ 1 _).integrable le_rfl
  have hYY : Integrable (fun ω => Y ω * Y ω) μ := (hY.fun_mul hY : MemLp _ 1 _).integrable le_rfl
  have hdom (ω : GaussianSeedPath) : |X ω * Y ω| ≤ (X ω * X ω + Y ω * Y ω)/2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|X ω|-|Y ω|), sq_abs (X ω), sq_abs (Y ω)]
  calc
    _ ≤ ∫ ω, (X ω * X ω + Y ω * Y ω)/2 ∂μ :=
      integral_mono hXY.abs ((hXX.add hYY).div_const _) hdom
    _ = (stationaryVariance i + stationaryVariance j)/2 := by
      rw [integral_div, integral_add hXX hYY]
      change ((∫ ω, gaussianFactor s i ω * gaussianFactor s i ω ∂gaussianSeedLaw) +
        (∫ ω, gaussianFactor t j ω * gaussianFactor t j ω ∂gaussianSeedLaw))/2 = _
      simp only [gaussianFactor_second, stationarySecondMoment, ite_true]
    _ ≤ _ := by linarith [stationaryVariance_le_sixteen i, stationaryVariance_le_sixteen j]

/-- Every coordinate of the endpoint in the estimating residual is O(T⁻¹) in L¹.
This bound is uniform in its two observation times. -/
theorem gaussianLagEndpoint_expected_abs (s t T : ℕ) (i j : Fin 4) :
    (∫ ω, |((T : ℝ)⁻¹ • (Matrix.diagonal autoregression * Matrix.vecMulVec
      (fun k => gaussianFactor s k ω) (fun k => gaussianFactor t k ω))) i j| ∂gaussianSeedLaw) ≤
      16 / (T : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (T : ℝ)⁻¹ := by positivity
  have he : (fun ω : GaussianSeedPath => |((T : ℝ)⁻¹ • (Matrix.diagonal autoregression *
      Matrix.vecMulVec (fun k => gaussianFactor s k ω) (fun k => gaussianFactor t k ω))) i j|) =
      fun ω => ((T : ℝ)⁻¹ * |autoregression i|) * |gaussianFactor s i ω * gaussianFactor t j ω| := by
    funext ω
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_vecMulVec, Matrix.mulVec_diagonal,
      Matrix.vecMulVec_apply, abs_mul, abs_of_nonneg hnonneg]
    ring
  rw [he, integral_const_mul]
  calc
    _ ≤ ((T : ℝ)⁻¹ * |autoregression i|) * 16 :=
      mul_le_mul_of_nonneg_left (gaussianFactor_twoTime_absProduct_le s t i j) (by positivity)
    _ ≤ ((T : ℝ)⁻¹ * 1) * 16 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (autoregression_abs_le_one i) hnonneg) (by norm_num)
    _ = _ := by ring

theorem gaussianLagEndpoint_sqrtTail (s t : ℕ) {T : ℕ} (hT : 0 < T) (i j : Fin 4)
    {ε : ℝ} (hε : 0 < ε) :
    gaussianSeedLaw.real {ω | ε ≤ Real.sqrt T * |((T : ℝ)⁻¹ • (Matrix.diagonal autoregression *
      Matrix.vecMulVec (fun k => gaussianFactor s k ω) (fun k => gaussianFactor t k ω))) i j|} ≤
      16 / (ε * Real.sqrt T) := by
  let f := fun ω => |((T : ℝ)⁻¹ • (Matrix.diagonal autoregression * Matrix.vecMulVec
      (fun k => gaussianFactor s k ω) (fun k => gaussianFactor t k ω))) i j|
  have hi : Integrable f gaussianSeedLaw := by
    have hp : Integrable (fun ω => gaussianFactor s i ω * gaussianFactor t j ω) gaussianSeedLaw :=
      ((gaussianFactor_memLp_two s i).fun_mul (gaussianFactor_memLp_two t j) : MemLp _ 1 _).integrable le_rfl
    have hp' := (hp.const_mul ((T : ℝ)⁻¹ * autoregression i)).abs
    simpa only [f, Matrix.smul_apply, smul_eq_mul, Matrix.mul_vecMulVec, Matrix.mulVec_diagonal,
      Matrix.vecMulVec_apply, mul_assoc] using hp'
  have hnonneg : 0 ≤ᵐ[gaussianSeedLaw] (fun ω => Real.sqrt T * f ω) :=
    .of_forall fun ω => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hm := mul_meas_ge_le_integral_of_nonneg hnonneg (hi.const_mul (Real.sqrt T)) ε
  rw [integral_const_mul] at hm
  have hE := gaussianLagEndpoint_expected_abs s t T i j
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT'
  have he : Real.sqrt T * (16 / (T : ℝ)) = 16 / Real.sqrt T := by
    field_simp [hT'.ne', hs.ne']
    nlinarith [Real.sq_sqrt hT'.le]
  have h := hm.trans (mul_le_mul_of_nonneg_left hE hs.le)
  rw [he] at h
  change gaussianSeedLaw.real {ω | ε ≤ Real.sqrt T * f ω} ≤ _
  apply (le_div_iff₀ (mul_pos hε hs)).2
  have h' := mul_le_mul_of_nonneg_right h hs.le
  rw [div_mul_cancel₀ _ hs.ne'] at h'
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h'

end

end PoetFormal.DynamicMatrixFactor
