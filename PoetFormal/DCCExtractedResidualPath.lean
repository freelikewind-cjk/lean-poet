import PoetFormal.DCCResidualMarginalPerturbation
import PoetFormal.DCCBiasFittedTarget

/-! The effect of replacing the residual path on its standardized shocks
and on the empirical target in equations (3.13)–(3.14). -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def initializedResidualGarchInput {d : ℕ} (θ : Fin d → MarginalQmlParam)
    (x : ℤ → Fin d → ℝ) : MarginalGarchInputs d 1 1 :=
  ⟨fun i => (θ i).val.1,fun _ i => (θ i).val.2.1,fun _ i => (θ i).val.2.2,
    fun t i => if 0 < t then x t i else 0,
    fun t i => if 0 < t then marginalQmlVariance (θ i)
      (fun j : ℕ => x ((j : ℤ)+1) i) (t-1).toNat else 1⟩

theorem initializedResidualGarchInput_eq_bias (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3) :
    initializedResidualGarchInput θ (fun t => biasVaryingReturn t ω) =
      biasSampleFittedGarchInput θ ω := rfl

private theorem initializedResidualGarchInput_variance_succ (θ : Fin 2 → MarginalQmlParam)
    (x : ℤ → Fin 2 → ℝ) (k : ℕ) (i : Fin 2) :
    (initializedResidualGarchInput θ x).variance ((k : ℤ)+1) i =
      marginalQmlVariance (θ i) (fun j : ℕ => x ((j : ℤ)+1) i) k := by
  simp [initializedResidualGarchInput,show (0 : ℤ) < (k : ℤ)+1 by omega]

private theorem initializedResidualGarchInput_variance_floor (θ : Fin 2 → MarginalQmlParam)
    (x : ℤ → Fin 2 → ℝ) (t : ℤ) (i : Fin 2) :
    (1/4 : ℝ) ≤ (initializedResidualGarchInput θ x).variance t i := by
  change (1/4 : ℝ) ≤ if 0 < t then _ else 1
  split
  · exact marginalQmlVariance_floor _ _ _
  · norm_num

private theorem sqrt_quarter : Real.sqrt (1/4 : ℝ) = 1/2 := by
  rw [show (1/4 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem initializedResidualGarchInput_stdev_norm (θ : Fin 2 → MarginalQmlParam)
    (x : ℤ → Fin 2 → ℝ) (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2) (t : ℕ) :
    ‖(initializedResidualGarchInput θ x).stdev (t : ℤ)‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro i
  change |Real.sqrt ((initializedResidualGarchInput θ x).variance (t : ℤ) i)| ≤ 2
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hV : (initializedResidualGarchInput θ x).variance (t : ℤ) i ≤ 4 := by
    rcases t with _ | k
    · norm_num [initializedResidualGarchInput]
    rw [Nat.cast_succ,initializedResidualGarchInput_variance_succ]
    let v (j : ℕ) := x ((j : ℤ)+1) i
    change marginalQmlVariance (θ i) v k ≤ 4
    obtain ⟨hω,ha,hb⟩ := (θ i).property.2
    induction k with
    | zero => norm_num [marginalQmlVariance]
    | succ k ih =>
      rw [marginalQmlVariance]
      have hSq : (v k)^2 ≤ 4 := by
        simpa only [sq_abs,show (2 : ℝ)^2 = 4 by norm_num] using
          pow_le_pow_left₀ (abs_nonneg (v k)) (hx k i) 2
      have hα := mul_le_mul ha hSq (sq_nonneg _) (by norm_num)
      have hβ := mul_le_mul hb ih
        ((by norm_num : (0 : ℝ) ≤ 1/4).trans (marginalQmlVariance_floor _ _ _)) (by norm_num)
      linarith only [hω,hα,hβ]
  exact (Real.sqrt_le_sqrt hV).trans_eq
    (by rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)])

theorem initializedResidualGarchInput_variance_error (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2)
    (hy : ∀ (j : ℕ) i, |y ((j : ℤ)+1) i| ≤ 2)
    (hxy : ∀ (j : ℕ), j < n → ∀ i, |x ((j : ℤ)+1) i-y ((j : ℤ)+1) i| ≤ ε)
    (k : ℕ) (hk : k ≤ n) (i : Fin 2) :
    |(initializedResidualGarchInput θ x).variance ((k : ℤ)+1) i -
      (initializedResidualGarchInput θ y).variance ((k : ℤ)+1) i| ≤ 2*ε := by
  rw [initializedResidualGarchInput_variance_succ,initializedResidualGarchInput_variance_succ]
  exact marginalQmlVariance_sample_error (θ i) hε (fun j _ => hx j i) (fun j _ => hy j i)
    (fun j hj => hxy j hj i) k hk

theorem initializedResidualGarchInput_stdev_error (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2)
    (hy : ∀ (j : ℕ) i, |y ((j : ℤ)+1) i| ≤ 2)
    (hxy : ∀ (j : ℕ), j < n → ∀ i, |x ((j : ℤ)+1) i-y ((j : ℤ)+1) i| ≤ ε)
    (k : ℕ) (hk : k ≤ n) :
    ‖(initializedResidualGarchInput θ x).stdev ((k : ℤ)+1) -
      (initializedResidualGarchInput θ y).stdev ((k : ℤ)+1)‖ ≤ 2*ε := by
  let g := initializedResidualGarchInput θ x
  let v := initializedResidualGarchInput θ y
  have h := marginalStdev_error_le g v ((k : ℤ)+1) (by norm_num : (0 : ℝ) < 1/4)
    (initializedResidualGarchInput_variance_floor θ x _)
    (initializedResidualGarchInput_variance_floor θ y _)
  rw [sqrt_quarter,show (2 : ℝ)*(1/2)=1 by norm_num,div_one] at h
  refine h.trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 ?_)
  intro i
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using
    initializedResidualGarchInput_variance_error θ hε hx hy hxy k hk i

theorem initializedResidualGarchInput_shock_bound (θ : Fin 2 → MarginalQmlParam)
    (x : ℤ → Fin 2 → ℝ) (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2) (t : ℕ) (i : Fin 2) :
    |standardizedMarginalShock (initializedResidualGarchInput θ x) (t : ℤ) i| ≤ 4 := by
  let g := initializedResidualGarchInput θ x
  have hV := initializedResidualGarchInput_variance_floor θ x (t : ℤ) i
  have hs := Real.sqrt_le_sqrt hV
  rw [sqrt_quarter] at hs
  have hp : 0 < Real.sqrt (g.variance (t : ℤ) i) := (by norm_num : (0 : ℝ) < 1/2).trans_le hs
  have hd : |g.data (t : ℤ) i| ≤ 2 := by
    rcases t with _ | k
    · norm_num [g,initializedResidualGarchInput]
    · rw [Nat.cast_succ]
      simpa [g,initializedResidualGarchInput,show (0 : ℤ) < (k : ℤ)+1 by omega] using hx k i
  change |g.data (t : ℤ) i/Real.sqrt (g.variance (t : ℤ) i)| ≤ _
  rw [abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hd hp.le).trans
    ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs).trans_eq (by norm_num))

theorem initializedResidualGarchInput_shock_error (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2)
    (hy : ∀ (j : ℕ) i, |y ((j : ℤ)+1) i| ≤ 2)
    (hxy : ∀ (j : ℕ), j < n → ∀ i, |x ((j : ℤ)+1) i-y ((j : ℤ)+1) i| ≤ ε)
    (t : ℕ) (ht : t ≤ n) (i : Fin 2) :
    |standardizedMarginalShock (initializedResidualGarchInput θ x) (t : ℤ) i -
      standardizedMarginalShock (initializedResidualGarchInput θ y) (t : ℤ) i| ≤ 18*ε := by
  rcases t with _ | k
  · simp only [Nat.cast_zero,standardizedMarginalShock,initializedResidualGarchInput,
      lt_irrefl,ite_false,zero_div,sub_self,abs_zero]
    positivity
  rw [Nat.cast_succ]
  let X := x ((k : ℤ)+1) i
  let Y := y ((k : ℤ)+1) i
  let U := (initializedResidualGarchInput θ x).variance ((k : ℤ)+1) i
  let V := (initializedResidualGarchInput θ y).variance ((k : ℤ)+1) i
  have hU : (1/4 : ℝ) ≤ U := initializedResidualGarchInput_variance_floor θ x _ _
  have hV : (1/4 : ℝ) ≤ V := initializedResidualGarchInput_variance_floor θ y _ _
  have hS : (1/2 : ℝ) ≤ Real.sqrt U := by simpa only [sqrt_quarter] using Real.sqrt_le_sqrt hU
  have hInv : |(Real.sqrt U)⁻¹-(Real.sqrt V)⁻¹| ≤ 8*ε := by
    have h := sqrt_inv_sub_abs_le (by norm_num : (0 : ℝ) < 1/4) hU hV
    rw [sqrt_quarter,show (2 : ℝ)*(1/2)^3=1/4 by norm_num] at h
    exact h.trans ((div_le_div_of_nonneg_right
      (initializedResidualGarchInput_variance_error θ hε hx hy hxy k (by omega) i)
      (by norm_num)).trans_eq (by ring))
  have hk : k < n := by omega
  have hd : |(X-Y)/Real.sqrt U| ≤ 2*ε := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (hxy k hk i) (Real.sqrt_nonneg _)).trans
      ((div_le_div_of_nonneg_left hε (by norm_num) hS).trans_eq (by ring))
  have hp := mul_le_mul (hy k i) hInv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hdata : (0 : ℤ) < (k : ℤ)+1 := by omega
  change |(if 0 < (k : ℤ)+1 then X else 0)/Real.sqrt U -
    (if 0 < (k : ℤ)+1 then Y else 0)/Real.sqrt V| ≤ _
  rw [ite_eq_left hdata,ite_eq_left hdata,show X/Real.sqrt U-Y/Real.sqrt V =
      (X-Y)/Real.sqrt U+Y*((Real.sqrt U)⁻¹-(Real.sqrt V)⁻¹) by simp only [div_eq_mul_inv]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  change |Y| * |(Real.sqrt U)⁻¹-(Real.sqrt V)⁻¹| ≤ _ at hp
  linarith only [hd,hp]

end
end PoetFormal.DCC
