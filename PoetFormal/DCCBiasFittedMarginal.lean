import PoetFormal.DCCBiasSampleGarchLaw
import PoetFormal.DCCBiasVaryingForecast

/-! Marginal GARCH fitting on the observed residuals. These bounds include
the initial transient, which is absent from an oracle normalization. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

def biasFittedMarginalDistance (θ : Fin 2 → MarginalQmlParam) : ℝ :=
  max (dist (θ 0) trueMarginalQmlParam) (dist (θ 1) trueMarginalQmlParam)

theorem biasFittedMarginalDistance_nonneg (θ : Fin 2 → MarginalQmlParam) : 0 ≤ biasFittedMarginalDistance θ :=
  dist_nonneg.trans (le_max_left _ _)

private theorem parameter_distance_le (θ : Fin 2 → MarginalQmlParam) (i : Fin 2) :
    dist (θ i) trueMarginalQmlParam ≤ biasFittedMarginalDistance θ := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Periods 1 through T are the observed residuals. The initialized filter
starts with variance one at period 1. The DCC presample shock is zero. -/
def biasSampleFittedGarchInput (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3) : MarginalGarchInputs 2 1 1 :=
  ⟨fun i => (θ i).val.1,fun _ i => (θ i).val.2.1,fun _ i => (θ i).val.2.2,
    fun t i => if 0 < t then biasVaryingReturn t ω i else 0,
    fun t i => if 0 < t then marginalQmlVariance (θ i)
      (fun j : ℕ => biasVaryingReturn ((j : ℤ)+1) ω i) (t-1).toNat else 1⟩

theorem biasSampleFittedGarchInput_variance_succ (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (k : ℕ) (i : Fin 2) : (biasSampleFittedGarchInput θ ω).variance ((k : ℤ)+1) i =
      marginalQmlVariance (θ i) (fun j : ℕ => biasVaryingReturn ((j : ℤ)+1) ω i) k := by
  simp [biasSampleFittedGarchInput,show (0 : ℤ) < (k : ℤ)+1 by omega]

theorem biasSampleFittedGarchInput_variance_bounds (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (t : ℤ) (i : Fin 2) : (1/4 : ℝ) ≤ (biasSampleFittedGarchInput θ ω).variance t i ∧
      (biasSampleFittedGarchInput θ ω).variance t i ≤ 4 := by
  by_cases ht : 0 < t
  · simp only [biasSampleFittedGarchInput,ite_eq_left ht]
    exact ⟨marginalQmlVariance_floor _ _ _,marginalQmlVariance_ceiling _ _
      (fun j => biasVaryingReturn_sq_le_two i ω ((j : ℤ)+1)) _⟩
  · norm_num [biasSampleFittedGarchInput,ht]

theorem biasSampleFittedGarchInput_variance_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (t : ℕ) (i : Fin 2) : |(biasSampleFittedGarchInput θ ω).variance (t : ℤ) i-biasVaryingVariance t ω i| ≤
      6*(1/2 : ℝ)^t+14*biasFittedMarginalDistance θ := by
  cases t with
  | zero =>
    rw [Nat.cast_zero]
    simp only [biasSampleFittedGarchInput,lt_irrefl,ite_false,pow_zero,mul_one]
    rw [abs_le]
    have h := biasVaryingVariance_bounds 0 ω i
    constructor <;> linarith only [h.1,h.2,biasFittedMarginalDistance_nonneg θ]
  | succ k =>
    rw [Nat.cast_succ,biasSampleFittedGarchInput_variance_succ,pow_succ]
    have h := biasMarginalQmlVariance_error i (θ i) ω k
    linarith only [h,parameter_distance_le θ i]

theorem biasSampleFittedGarchInput_stdev_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3) (t : ℕ) :
    ‖(biasSampleFittedGarchInput θ ω).stdev (t : ℤ)-(biasVaryingGarchInput ω).stdev (t : ℤ)‖ ≤
      6*(1/2 : ℝ)^t+14*biasFittedMarginalDistance θ := by
  have hTrue (i : Fin 2) : (1/4 : ℝ) ≤ (biasVaryingGarchInput ω).variance (t : ℤ) i :=
    (by norm_num : (1/4 : ℝ) ≤ 1/2).trans (biasVaryingVariance_bounds t ω i).1
  have h := marginalStdev_error_le (biasSampleFittedGarchInput θ ω) (biasVaryingGarchInput ω) (t : ℤ)
    (by norm_num : (0 : ℝ) < 1/4) (fun i => (biasSampleFittedGarchInput_variance_bounds θ ω t i).1) hTrue
  have hs : Real.sqrt (1/4 : ℝ) = 1/2 := by rw [show (1/4 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hs,show (2 : ℝ)*(1/2)=1 by norm_num,div_one] at h
  have hn : 0 ≤ 6*(1/2 : ℝ)^t+14*biasFittedMarginalDistance θ :=
    add_nonneg (by positivity) (mul_nonneg (by norm_num) (biasFittedMarginalDistance_nonneg θ))
  refine h.trans ((pi_norm_le_iff_of_nonneg hn).2 ?_)
  intro i
  simpa only [Pi.sub_apply,Real.norm_eq_abs,biasVaryingGarchInput] using biasSampleFittedGarchInput_variance_error θ ω t i

private theorem return_abs_le_two (t : ℤ) (ω : SeedPath 3) (i : Fin 2) : |biasVaryingReturn t ω i| ≤ 2 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num)

private theorem sqrt_quarter : Real.sqrt (1/4 : ℝ) = 1/2 := by
  rw [show (1/4 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem biasSampleFittedGarchInput_shock_abs_le (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (t : ℕ) (i : Fin 2) : |standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ) i| ≤ 4 := by
  have hv := (biasSampleFittedGarchInput_variance_bounds θ ω t i).1
  have hs := Real.sqrt_le_sqrt hv
  rw [sqrt_quarter] at hs
  have hp := Real.sqrt_pos.2 ((by norm_num : (0 : ℝ) < 1/4).trans_le hv)
  have hd : |(biasSampleFittedGarchInput θ ω).data (t : ℤ) i| ≤ 2 := by
    change |if 0 < (t : ℤ) then biasVaryingReturn t ω i else 0| ≤ 2
    split <;> first | exact return_abs_le_two _ _ _ | norm_num
  unfold standardizedMarginalShock MarginalGarchInputs.stdev
  rw [abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hd hp.le).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs).trans_eq (by norm_num))

theorem biasVaryingGarchInput_shock_abs_le (ω : SeedPath 3) (t : ℕ) (i : Fin 2) :
    |standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ) i| ≤ 4 := by
  rw [biasVaryingGarchInput_standardized]
  exact (biasInnovation_abs_le _ _ _ _).trans (by norm_num)

set_option maxHeartbeats 550000 in
theorem biasSampleFittedGarchInput_shock_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (t : ℕ) (i : Fin 2) :
    |standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ) i -
      standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ) i| ≤
        112*((1/2 : ℝ)^t+biasFittedMarginalDistance θ) := by
  by_cases ht : 0 < t
  · let H := (biasSampleFittedGarchInput θ ω).variance (t : ℤ) i
    let V := biasVaryingVariance (t : ℤ) ω i
    let y := biasVaryingReturn (t : ℤ) ω i
    have hH : (1/4 : ℝ) ≤ H := (biasSampleFittedGarchInput_variance_bounds θ ω t i).1
    have hV : (1/4 : ℝ) ≤ V := (by norm_num : (1/4 : ℝ) ≤ 1/2).trans (biasVaryingVariance_bounds t ω i).1
    have h := sqrt_inv_sub_abs_le (by norm_num : (0 : ℝ) < 1/4) hH hV
    rw [sqrt_quarter,show (2 : ℝ)*(1/2)^3=1/4 by norm_num] at h
    have hy : |y| ≤ 2 := return_abs_le_two _ _ _
    have he := biasSampleFittedGarchInput_variance_error θ ω t i
    have ht' : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht
    unfold standardizedMarginalShock MarginalGarchInputs.stdev
    change |(if 0 < (t : ℤ) then y else 0) / Real.sqrt H-y/Real.sqrt V| ≤ _
    rw [ite_eq_left ht',show y/Real.sqrt H-y/Real.sqrt V = y*((Real.sqrt H)⁻¹-(Real.sqrt V)⁻¹) by
      simp only [div_eq_mul_inv]; ring,abs_mul]
    have hE : |(Real.sqrt H)⁻¹-(Real.sqrt V)⁻¹| ≤ 4*(6*(1/2 : ℝ)^t+14*biasFittedMarginalDistance θ) :=
      h.trans ((div_le_div_of_nonneg_right he (by norm_num)).trans_eq (by ring))
    have hp := mul_le_mul hy hE (abs_nonneg _) (by norm_num)
    have hpow : 0 ≤ (1/2 : ℝ)^t := by positivity
    linarith only [hp,hpow]
  · have hz : t = 0 := Nat.eq_zero_of_not_pos ht
    subst t
    have h := biasVaryingGarchInput_shock_abs_le ω 0 i
    change |(0 : ℝ) / Real.sqrt 1-standardizedMarginalShock (biasVaryingGarchInput ω) (0 : ℤ) i| ≤ _
    rw [zero_div,zero_sub,abs_neg,pow_zero]
    exact h.trans (by linarith only [biasFittedMarginalDistance_nonneg θ])

private theorem shock_sq_floor (ω : SeedPath 3) (s : ℤ) (i : Fin 2) : (1/25 : ℝ) ≤ (biasShockPath s ω i)^2 := by
  unfold biasShockPath
  rw [biasInnovation_square]
  fin_cases i <;> cases (ω s).2.2 2 <;> norm_num [biasAmplitude]

theorem biasSampleFittedGarchInput_shock_sq_floor (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (t : ℕ) (ht : 0 < t) (i : Fin 2) :
    (1/200 : ℝ) ≤ (standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ) i)^2 := by
  let H := (biasSampleFittedGarchInput θ ω).variance (t : ℤ) i
  have hHp : 0 < H := (by norm_num : (0 : ℝ) < 1/4).trans_le (biasSampleFittedGarchInput_variance_bounds θ ω t i).1
  have hH := (biasSampleFittedGarchInput_variance_bounds θ ω t i).2
  have hR : (1/50 : ℝ) ≤ (biasVaryingReturn (t : ℤ) ω i)^2 := by
    rw [biasVaryingReturn_sq]
    exact (show (1/50 : ℝ) = (1/2)*(1/25) by norm_num).le.trans
      (mul_le_mul (biasVaryingVariance_bounds t ω i).1 (shock_sq_floor ω t i) (by norm_num)
        ((by norm_num : (0 : ℝ) ≤ 1/2).trans (biasVaryingVariance_bounds t ω i).1))
  have ht' : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht
  change (1/200 : ℝ) ≤ ((if 0 < (t : ℤ) then biasVaryingReturn t ω i else 0)/Real.sqrt H)^2
  rw [ite_eq_left ht',div_pow,Real.sq_sqrt hHp.le,le_div_iff₀ hHp]
  linarith only [hR,hH]

theorem biasVaryingGarchInput_shock_sq_floor (ω : SeedPath 3) (t : ℕ) (i : Fin 2) :
    (1/200 : ℝ) ≤ (standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ) i)^2 := by
  rw [biasVaryingGarchInput_standardized]
  exact (by norm_num : (1/200 : ℝ) ≤ 1/25).trans (shock_sq_floor ω t i)

end
end PoetFormal.DCC
