import PoetFormal.DecisionRisk

/-! The geometric part of the DCC minimax proof: with sign observations and
known persistence 1/4, changing the unknown response parameter by δ changes
the truncated forecast by at least Nδ/3 in operator norm. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal.DCC

noncomputable section

def lagMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec x x - 1

/-- History index 0 denotes the most recent observation. -/
def truncatedResponse {N : ℕ} (history : ℕ → Fin N → ℝ) (T : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ k ∈ Finset.range T, (1/4 : ℝ) ^ k • lagMatrix (history k)

def truncatedForecast {N : ℕ} (a : ℝ) (history : ℕ → Fin N → ℝ) (T : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 + a • truncatedResponse history T

def fullHistoryForecast {N : ℕ} (a : ℝ) (history : ℕ → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 + a • ∑' k, (1/4 : ℝ)^k • lagMatrix (history k)

theorem outerProduct_opNorm_le {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ^ 2 = 1) :
    ‖Matrix.vecMulVec x x‖ ≤ (N : ℝ) := by
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  have hu : ‖u‖ ^ 2 = (N : ℝ) := by
    simp [u, EuclideanSpace.real_norm_sq_eq, hx]
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg N)
  intro y
  change ‖WithLp.toLp 2 (Matrix.vecMulVec x x *ᵥ WithLp.ofLp y)‖ ≤ _
  rw [Matrix.vecMulVec_mulVec]
  let d := x ⬝ᵥ WithLp.ofLp y
  have heq : WithLp.toLp 2 (MulOpposite.op d • x) = d • u := by
    ext i
    change x i * d = d * x i
    exact mul_comm _ _
  have hd : ‖d‖ ≤ ‖u‖ * ‖y‖ := by
    simpa [d, u, Real.norm_eq_abs, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm x (WithLp.ofLp y)] using
      abs_real_inner_le_norm u y
  rw [heq, norm_smul]
  calc
    _ ≤ (‖u‖ * ‖y‖) * ‖u‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = (N : ℝ) * ‖y‖ := by rw [← hu]; ring

theorem lagMatrix_opNorm_le {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ^ 2 = 1) :
    ‖lagMatrix x‖ ≤ (N : ℝ) + 1 := by
  have hunit : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖WithLp.toLp 2 ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ WithLp.ofLp y)‖ ≤ _
    simp
  exact (norm_sub_le _ _).trans (add_le_add (outerProduct_opNorm_le x hx) hunit)

theorem forecastSeries_summable {N : ℕ} (history : ℕ → Fin N → ℝ)
    (hs : ∀ k i, history k i ^ 2 = 1) :
    Summable (fun k => (1/4 : ℝ)^k • lagMatrix (history k)) := by
  have h₀ : (0 : ℝ) ≤ 1/4 := by norm_num
  have h₁ : (1/4 : ℝ) < 1 := by norm_num
  refine .of_norm_bounded ((summable_geometric_of_lt_one h₀ h₁).mul_left ((N : ℝ)+1)) fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ _),
    mul_comm ((1/4 : ℝ)^k)]
  exact mul_le_mul_of_nonneg_right (lagMatrix_opNorm_le _ (hs k)) (pow_nonneg h₀ _)

theorem fullHistoryForecast_apply {N : ℕ} (a : ℝ) (history : ℕ → Fin N → ℝ)
    (hs : ∀ k i, history k i ^ 2 = 1) (i j : Fin N) :
    fullHistoryForecast a history i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j + a *
      ∑' k : ℕ, (1/4 : ℝ)^k *
        (history k i * history k j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) := by
  let e : Matrix (Fin N) (Fin N) ℝ →+ ℝ :=
    { toFun := fun M => M i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he : Continuous e := continuous_apply_apply i j
  have hsum := (forecastSeries_summable history hs).map_tsum e he
  change (∑' k : ℕ, (1/4 : ℝ)^k • lagMatrix (history k)) i j = _ at hsum
  simp only [fullHistoryForecast, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsum]
  rfl

theorem fullHistoryForecast_recursion {N : ℕ} (a : ℝ) (history : ℕ → Fin N → ℝ)
    (hs : ∀ k i, history k i ^ 2 = 1) :
    fullHistoryForecast a history =
      (1-a-1/4) • (1 : Matrix (Fin N) (Fin N) ℝ) + a • Matrix.vecMulVec (history 0) (history 0) +
        (1/4 : ℝ) • fullHistoryForecast a (fun k => history (k+1)) := by
  let f := fun k : ℕ => (1/4 : ℝ)^k • lagMatrix (history k)
  have hf : Summable f := forecastSeries_summable history hs
  have ht : (∑' k, f (k+1)) =
      (1/4 : ℝ) • ∑' k : ℕ, (1/4 : ℝ)^k • lagMatrix (history (k+1)) := by
    simp_rw [f, pow_succ', mul_smul]
    exact (forecastSeries_summable (fun k => history (k+1)) (fun k => hs (k+1))).tsum_const_smul _
  change 1 + a • (∑' k, f k) = _
  rw [hf.tsum_eq_zero_add, ht]
  ext i j
  simp only [f, pow_zero, one_smul, lagMatrix, fullHistoryForecast, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem forecast_truncation_error {N : ℕ} (a : ℝ) (history : ℕ → Fin N → ℝ)
    (T : ℕ) (hs : ∀ k i, history k i ^ 2 = 1) :
    ‖truncatedForecast a history T - fullHistoryForecast a history‖ ≤
      |a| * ((N : ℝ) + 1) * (1/4)^T / (1 - 1/4) := by
  let f := fun k : ℕ => (1/4 : ℝ)^k • lagMatrix (history k)
  have h₀ : (0 : ℝ) ≤ 1/4 := by norm_num
  have h₁ : (1/4 : ℝ) < 1 := by norm_num
  have hb : ∀ k, ‖f k‖ ≤ ((N : ℝ) + 1) * (1/4)^k := by
    intro k
    rw [show f k = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ _),
      mul_comm ((1/4 : ℝ)^k)]
    exact mul_le_mul_of_nonneg_right (lagMatrix_opNorm_le _ (hs k)) (pow_nonneg h₀ _)
  have hf : Summable f := forecastSeries_summable history hs
  have ht := norm_sub_le_of_geometric_bound_of_hasSum h₁ hb hf.hasSum T
  have heq : truncatedForecast a history T - fullHistoryForecast a history =
      a • ((∑ k ∈ Finset.range T, f k) - ∑' k, f k) := by
    simp only [truncatedForecast, fullHistoryForecast, truncatedResponse, f, smul_sub,
      add_sub_add_left_eq_sub]
  rw [heq, norm_smul, Real.norm_eq_abs]
  simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left ht (abs_nonneg a)

theorem truncatedForecast_recursion {N : ℕ} (a : ℝ) (history : ℕ → Fin N → ℝ)
    (T : ℕ) :
    truncatedForecast a history (T + 1) =
      (1 - a - 1/4) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        a • Matrix.vecMulVec (history 0) (history 0) +
        (1/4 : ℝ) • truncatedForecast a (fun k => history (k + 1)) T := by
  have h : truncatedResponse history (T + 1) =
      lagMatrix (history 0) + (1/4 : ℝ) • truncatedResponse (fun k => history (k + 1)) T := by
    unfold truncatedResponse
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_smul, pow_succ, Finset.smul_sum, smul_smul,
      mul_comm (1/4 : ℝ), add_comm]
  unfold truncatedForecast
  rw [h]
  ext i j
  simp only [lagMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem truncatedForecast_diagonal {N : ℕ} (a : ℝ) (history : ℕ → Fin N → ℝ)
    (T : ℕ) (hs : ∀ k i, history k i ^ 2 = 1) (i : Fin N) :
    truncatedForecast a history T i i = 1 := by
  have hz (k : ℕ) : lagMatrix (history k) i i = 0 := by
    simp [lagMatrix, Matrix.vecMulVec, ← pow_two, hs]
  simp [truncatedForecast, truncatedResponse, Matrix.sum_apply, hz]

private theorem quadraticRisk_eq_dotProduct {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    quadraticRisk A (WithLp.toLp 2 x) = x ⬝ᵥ (A *ᵥ x) := by
  simp [quadraticRisk, matrixOperator, PiLp.inner_apply, dotProduct, mul_comm]

theorem response_quadratic_lower {N T : ℕ} (hN : 2 ≤ N) (hT : 0 < T)
    (history : ℕ → Fin N → ℝ) (hs : ∀ i, history 0 i ^ 2 = 1) :
    (N : ℝ) ^ 2 / 3 ≤
      quadraticRisk (truncatedResponse history T) (WithLp.toLp 2 (history 0)) := by
  let x := history 0
  have hx : x ⬝ᵥ x = (N : ℝ) := by
    simp [x, dotProduct, ← pow_two, hs]
  have hsum : (∑ k ∈ Finset.range T, (1/4 : ℝ) ^ k) ≤ 4/3 := by
    clear hT
    induction T with
    | zero => norm_num
    | succ T ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ, ← Finset.sum_mul]
      linarith
  have hfirst : (N : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.range T, (1/4 : ℝ) ^ k * (x ⬝ᵥ history k)^2 := by
    have h := Finset.single_le_sum (f := fun k : ℕ =>
      (1/4 : ℝ)^k * (x ⬝ᵥ history k)^2)
      (fun k (_ : k ∈ Finset.range T) => mul_nonneg (by positivity) (sq_nonneg _))
      (Finset.mem_range.mpr hT)
    simpa only [pow_zero, one_mul, show history 0 = x from rfl, hx] using h
  have heval (k : ℕ) : x ⬝ᵥ (lagMatrix (history k) *ᵥ x) =
      (x ⬝ᵥ history k)^2 - (N : ℝ) := by
    rw [lagMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_sub, dotProduct_smul, hx, dotProduct_comm (history k) x]
    change (x ⬝ᵥ history k) * (x ⬝ᵥ history k) - (N : ℝ) = _
    rw [pow_two]
  rw [quadraticRisk_eq_dotProduct]
  change (N : ℝ)^2/3 ≤ x ⬝ᵥ (truncatedResponse history T *ᵥ x)
  simp only [truncatedResponse, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, heval, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) ≤ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hsum hn0, mul_nonneg hn0 (sub_nonneg.mpr hn)]

theorem response_opNorm_lower {N T : ℕ} (hN : 2 ≤ N) (hT : 0 < T)
    (history : ℕ → Fin N → ℝ) (hs : ∀ i, history 0 i ^ 2 = 1) :
    (N : ℝ) / 3 ≤ ‖truncatedResponse history T‖ := by
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (history 0)
  have hx : ‖x‖ ^ 2 = (N : ℝ) := by
    simp [x, EuclideanSpace.real_norm_sq_eq, hs]
  have hr := response_quadratic_lower hN hT history hs
  have hop := quadratic_risk_error (A := 0)
    (B := truncatedResponse history T) (ε := ‖truncatedResponse history T‖)
    (by rw [sub_zero]) x
  have hzero : quadraticRisk (0 : Matrix (Fin N) (Fin N) ℝ) x = 0 := by
    simp [quadraticRisk, matrixOperator]
  rw [hzero, sub_zero] at hop
  rw [hx] at hop
  have h := hr.trans ((le_abs_self _).trans hop)
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_right _ hpos
  nlinarith

theorem truncatedForecast_separation {N T : ℕ} (hN : 2 ≤ N) (hT : 0 < T)
    (history : ℕ → Fin N → ℝ) (hs : ∀ i, history 0 i ^ 2 = 1) (a₀ a₁ : ℝ) :
    |a₁ - a₀| * ((N : ℝ) / 3) ≤
      ‖truncatedForecast a₁ history T - truncatedForecast a₀ history T‖ := by
  have heq : truncatedForecast a₁ history T - truncatedForecast a₀ history T =
      (a₁ - a₀) • truncatedResponse history T := by
    simp [truncatedForecast, sub_smul]
  rw [heq, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (response_opNorm_lower hN hT history hs) (abs_nonneg _)

/-- The two-point testing step allows both targets to depend on the same
    observed data. The overlap on the left is one minus total variation
    when p₀ and p₁ are probability mass functions. -/
theorem overlap_le_errorMass {Obs Result : Type*} [Fintype Obs] [PseudoMetricSpace Result]
    (p₀ p₁ : Obs → ℝ) (hp₁ : ∀ z, 0 ≤ p₁ z)
    (f g₀ g₁ : Obs → Result) (δ : ℝ) (hsep : ∀ z, 2 * δ ≤ dist (g₀ z) (g₁ z)) :
    (∑ z, min (p₀ z) (p₁ z)) ≤
      (∑ z, if δ ≤ dist (f z) (g₀ z) then p₀ z else 0) +
      (∑ z, if δ ≤ dist (f z) (g₁ z) then p₁ z else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases h₀ : δ ≤ dist (f z) (g₀ z)
  · simp only [h₀, ite_true]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by split_ifs <;> simp [hp₁]))
  · have h₁ : δ ≤ dist (f z) (g₁ z) := by
      have htri := dist_triangle (g₀ z) (f z) (g₁ z)
      rw [dist_comm (g₀ z) (f z)] at htri
      linarith [hsep z]
    simp [h₀, h₁]

end

end PoetFormal.DCC
