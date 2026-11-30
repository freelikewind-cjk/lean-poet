import PoetFormal.DynamicMatrixFactorGaussianScore

/-! Empirical second moments of the diagonal Gaussian matrix autoregression.
The centered coordinate products obey a scalar conditional-mean recursion. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "μ" => gaussianSeedLaw

local instance : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv' (r := 4), ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩

private theorem factorMemLpFour (t : ℕ) (i : Fin 4) :
    MemLp (gaussianFactor t i) 4 μ :=
  (gaussianFactor_hasLaw t i).memLp (memLp_id_gaussianReal' 4 (by norm_num))

private theorem innovationMemLpFour (t : ℕ) (i : Fin 4) :
    MemLp (fun ω : GaussianSeedPath => ω (some t,i)) 4 μ := by
  have h : HasLaw (fun ω : GaussianSeedPath => ω (some t,i)) (seedMarginal (some t,i)) μ :=
    ⟨(measurable_pi_apply _).aemeasurable, seedGaussianLaw _⟩
  exact h.memLp (memLp_id_gaussianReal' 4 (by norm_num))

theorem gaussianFactor_mul_innovation_memLp_two (s t : ℕ) (i j : Fin 4) :
    MemLp (fun ω => gaussianFactor s i ω * ω (some t,j)) 2 μ :=
  (factorMemLpFour s i).fun_mul (innovationMemLpFour t j)

private def centeredFactorProduct (i j : Fin 4) (t : ℕ) (ω : GaussianSeedPath) : ℝ :=
  gaussianFactor t i ω * gaussianFactor t j ω - stationarySecondMoment i j

private theorem centeredFactorProduct_measurable (i j : Fin 4) (t : ℕ) :
    Measurable[gaussianPast t] (centeredFactorProduct i j t) :=
  ((gaussianFactor_measurable_past t i).mul (gaussianFactor_measurable_past t j)).sub measurable_const

private theorem centeredFactorProduct_memLp (i j : Fin 4) (t : ℕ) :
    MemLp (centeredFactorProduct i j t) 2 μ :=
  ((factorMemLpFour t i).fun_mul (factorMemLpFour t j)).sub (memLp_const _)

private theorem factorInnovation_product_mean_zero {t : ℕ} {Y : GaussianSeedPath → ℝ}
    (hY : Measurable[gaussianPast t] Y) (i j : Fin 4) :
    (∫ ω, Y ω * (gaussianFactor t i ω * ω (some t,j)) ∂μ) = 0 := by
  have hX := hY.mul (gaussianFactor_measurable_past t i)
  have h := (gaussianPast_indep_innovation hX).comp measurable_id (measurable_pi_apply j)
  have he := h.integral_fun_mul_eq_mul_integral
    (hX.mono (gaussianPast_le t) le_rfl).aestronglyMeasurable
    (measurable_pi_apply (some t,j)).aestronglyMeasurable
  simpa only [Function.comp_def, id_eq, Pi.mul_apply, innovationVector, seedMean, mul_zero, mul_assoc] using he

private theorem centeredInnovation_product_mean_zero {t : ℕ} {Y : GaussianSeedPath → ℝ}
    (hY : Measurable[gaussianPast t] Y) (i j : Fin 4) :
    (∫ ω, Y ω * (ω (some t,i) * ω (some t,j) - innovationSecondMoment i j) ∂μ) = 0 := by
  let g (x : Fin 4 → ℝ) := x i * x j - innovationSecondMoment i j
  have hg : Measurable g := ((measurable_pi_apply i).mul (measurable_pi_apply j)).sub measurable_const
  have h := (gaussianPast_indep_innovation hY).comp measurable_id hg
  have hm : (∫ ω, g (innovationVector t ω) ∂μ) = 0 := by
    change (∫ ω, ω (some t,i) * ω (some t,j) - innovationSecondMoment i j ∂μ) = 0
    rw [integral_sub (seedProduct_integrable _ _) (integrable_const _), gaussianInnovation_second]
    simp
  have he := h.integral_fun_mul_eq_mul_integral
    (hY.mono (gaussianPast_le t) le_rfl).aestronglyMeasurable
    (hg.comp (innovationVector_measurable t)).aestronglyMeasurable
  change (∫ ω, Y ω * g (innovationVector t ω) ∂μ) =
    (∫ ω, Y ω ∂μ) * (∫ ω, g (innovationVector t ω) ∂μ) at he
  rw [hm, mul_zero] at he
  exact he

/-- Testing a centered factor product at the next time against a square
integrable function of the past multiplies the current cross moment by the
product of the coordinate autoregression parameters. -/
private theorem centeredFactorProduct_step (i j : Fin 4) (t : ℕ) {Y : GaussianSeedPath → ℝ}
    (hY : Measurable[gaussianPast t] Y) (hYp : MemLp Y 2 μ) :
    (∫ ω, Y ω * centeredFactorProduct i j (t+1) ω ∂μ) =
      (autoregression i * autoregression j) * (∫ ω, Y ω * centeredFactorProduct i j t ω ∂μ) := by
  let a := autoregression i
  let b := autoregression j
  let Z := centeredFactorProduct i j t
  let A (ω : GaussianSeedPath) := gaussianFactor t i ω * ω (some t,j)
  let B (ω : GaussianSeedPath) := gaussianFactor t j ω * ω (some t,i)
  let D (ω : GaussianSeedPath) := ω (some t,i) * ω (some t,j) - innovationSecondMoment i j
  have hAp : MemLp A 2 μ := (factorMemLpFour t i).fun_mul (innovationMemLpFour t j)
  have hBp : MemLp B 2 μ := (factorMemLpFour t j).fun_mul (innovationMemLpFour t i)
  have hDp : MemLp D 2 μ :=
    ((innovationMemLpFour t i).fun_mul (innovationMemLpFour t j)).sub (memLp_const _)
  have hZi := (hYp.fun_mul (centeredFactorProduct_memLp i j t) : MemLp _ 1 μ).integrable le_rfl
  have hAi := (hYp.fun_mul hAp : MemLp _ 1 μ).integrable le_rfl
  have hBi := (hYp.fun_mul hBp : MemLp _ 1 μ).integrable le_rfl
  have hDi := (hYp.fun_mul hDp : MemLp _ 1 μ).integrable le_rfl
  have hpoint (ω : GaussianSeedPath) :
      Y ω * centeredFactorProduct i j (t+1) ω =
        (((a*b) * (Y ω * Z ω) + a * (Y ω * A ω)) + b * (Y ω * B ω)) + Y ω * D ω := by
    have h := congrArg (Y ω * ·) (stationarySecondMoment_fixedPoint i j)
    simp only [centeredFactorProduct, gaussianFactor, a, b, Z, A, B, D]
    linear_combination h
  have hA : (∫ ω, Y ω * A ω ∂μ) = 0 := factorInnovation_product_mean_zero hY i j
  have hB : (∫ ω, Y ω * B ω ∂μ) = 0 := factorInnovation_product_mean_zero hY j i
  have hD : (∫ ω, Y ω * D ω ∂μ) = 0 := centeredInnovation_product_mean_zero hY i j
  simp_rw [hpoint]
  rw [integral_add (f := fun ω => a*b*(Y ω*Z ω) + a*(Y ω*A ω) + b*(Y ω*B ω))
      (((hZi.const_mul (a*b)).add (hAi.const_mul a)).add (hBi.const_mul b)) hDi,
    integral_add (f := fun ω => a*b*(Y ω*Z ω) + a*(Y ω*A ω))
      ((hZi.const_mul (a*b)).add (hAi.const_mul a)) (hBi.const_mul b),
    integral_add (hZi.const_mul (a*b)) (hAi.const_mul a)]
  simp only [integral_const_mul, hA, hB, hD, mul_zero, add_zero, a, b]

private def factorFourthMoment (i : Fin 4) : ℝ :=
  ∫ x : ℝ, x^4 ∂gaussianReal 0 (Real.toNNReal (stationaryVariance i))

private def productSquareBound (i j : Fin 4) : ℝ :=
  factorFourthMoment i + factorFourthMoment j + 2 * (stationarySecondMoment i j)^2

private theorem productSquareBound_nonneg (i j : Fin 4) : 0 ≤ productSquareBound i j :=
  add_nonneg (add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity))
    (by positivity)

private theorem centeredFactorProduct_second_le (i j : Fin 4) (t : ℕ) :
    (∫ ω, (centeredFactorProduct i j t ω)^2 ∂μ) ≤ productSquareBound i j := by
  have hi (k : Fin 4) : Integrable (fun ω => (gaussianFactor t k ω)^4) μ := by
    have h := factorMemLpFour t k
    have h₂ := (h.fun_mul h : MemLp _ 2 μ)
    convert (h₂.fun_mul h₂ : MemLp _ 1 μ).integrable le_rfl using 1
    funext ω
    ring
  have hf (k : Fin 4) : (∫ ω, (gaussianFactor t k ω)^4 ∂μ) = factorFourthMoment k :=
    (gaussianFactor_hasLaw t k).integral_comp (f := fun x => x^4)
      (measurable_id.pow_const 4).aestronglyMeasurable
  have hZ := centeredFactorProduct_memLp i j t
  have hZi : Integrable (fun ω => (centeredFactorProduct i j t ω)^2) μ := by
    simpa only [pow_two] using (hZ.fun_mul hZ : MemLp _ 1 μ).integrable le_rfl
  calc
    _ ≤ ∫ ω, (gaussianFactor t i ω)^4 + (gaussianFactor t j ω)^4 +
      2 * (stationarySecondMoment i j)^2 ∂μ := by
      apply integral_mono hZi (((hi i).add (hi j)).add (integrable_const _))
      intro ω
      dsimp [centeredFactorProduct]
      nlinarith [sq_nonneg (gaussianFactor t i ω * gaussianFactor t j ω + stationarySecondMoment i j),
        sq_nonneg ((gaussianFactor t i ω)^2 - (gaussianFactor t j ω)^2)]
    _ = _ := by
      rw [integral_add (f := fun ω => (gaussianFactor t i ω)^4 + (gaussianFactor t j ω)^4)
          ((hi i).add (hi j)) (integrable_const (2 * (stationarySecondMoment i j)^2)),
        integral_add (hi i) (hi j), hf, hf]
      simp [productSquareBound]

private def centeredFactorSum (i j : Fin 4) (n : ℕ) (ω : GaussianSeedPath) : ℝ :=
  ∑ k ∈ Finset.range n, centeredFactorProduct i j (k+1) ω

private theorem centeredFactorSum_measurable (i j : Fin 4) (n : ℕ) :
    Measurable[gaussianPast n] (centeredFactorSum i j n) := by
  let _ : MeasurableSpace GaussianSeedPath := gaussianPast n
  exact Finset.measurable_sum _ fun k hk =>
    (centeredFactorProduct_measurable i j (k+1)).mono
      (gaussianPast_mono (by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl

private theorem centeredFactorSum_memLp (i j : Fin 4) (n : ℕ) :
    MemLp (centeredFactorSum i j n) 2 μ :=
  memLp_finsetSum _ fun k _ => centeredFactorProduct_memLp i j (k+1)

private theorem centeredFactorSum_succ (i j : Fin 4) (n : ℕ) (ω : GaussianSeedPath) :
    centeredFactorSum i j (n+1) ω = centeredFactorSum i j n ω + centeredFactorProduct i j (n+1) ω :=
  Finset.sum_range_succ _ _

private theorem factorRegressionProduct_bounds (i j : Fin 4) :
    0 ≤ autoregression i * autoregression j ∧ autoregression i * autoregression j < 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [autoregression]

private def centeredFactorSumConstant (i j : Fin 4) : ℝ :=
  2 * (autoregression i * autoregression j) *
    (productSquareBound i j / (1 - autoregression i * autoregression j)) + productSquareBound i j

private theorem centeredFactorSumConstant_nonneg (i j : Fin 4) : 0 ≤ centeredFactorSumConstant i j := by
  unfold centeredFactorSumConstant
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (factorRegressionProduct_bounds i j).1)
      (div_nonneg (productSquareBound_nonneg i j) (sub_nonneg.mpr (factorRegressionProduct_bounds i j).2.le)))
    (productSquareBound_nonneg i j)

private theorem centeredFactorSum_moment_bounds (i j : Fin 4) (n : ℕ) :
    ((∫ ω, centeredFactorSum i j n ω * centeredFactorProduct i j n ω ∂μ) ≤
      productSquareBound i j / (1 - autoregression i * autoregression j)) ∧
    ((∫ ω, (centeredFactorSum i j n ω)^2 ∂μ) ≤ centeredFactorSumConstant i j * n) := by
  let r := autoregression i * autoregression j
  let C := productSquareBound i j
  let M := C / (1 - r)
  have hr := factorRegressionProduct_bounds i j
  have hC : 0 ≤ C := productSquareBound_nonneg i j
  have hM : 0 ≤ M := div_nonneg hC (sub_nonneg.mpr hr.2.le)
  have hMrec : r*M+C = M := by
    have hden : 1-r ≠ 0 := sub_ne_zero.mpr hr.2.ne.symm
    dsimp [M]
    field_simp
    ring
  change (_ ≤ M) ∧ (_ ≤ (2*r*M+C)*n)
  induction n with
  | zero => simpa [centeredFactorSum] using hM
  | succ n ih =>
    let S := centeredFactorSum i j n
    let Z := centeredFactorProduct i j (n+1)
    have hSp := centeredFactorSum_memLp i j n
    have hZp := centeredFactorProduct_memLp i j (n+1)
    have hSi : Integrable (fun ω => (S ω)^2) μ := by
      simpa only [pow_two] using (hSp.fun_mul hSp : MemLp _ 1 μ).integrable le_rfl
    have hZi : Integrable (fun ω => (Z ω)^2) μ := by
      simpa only [pow_two] using (hZp.fun_mul hZp : MemLp _ 1 μ).integrable le_rfl
    have hSZi : Integrable (fun ω => S ω * Z ω) μ :=
      (hSp.fun_mul hZp : MemLp _ 1 μ).integrable le_rfl
    have hprod : (∫ ω, S ω * Z ω ∂μ) ≤ r*M := by
      rw [centeredFactorProduct_step i j n (centeredFactorSum_measurable i j n) hSp]
      exact mul_le_mul_of_nonneg_left ih.1 hr.1
    have hZbound : (∫ ω, (Z ω)^2 ∂μ) ≤ C := centeredFactorProduct_second_le i j (n+1)
    constructor
    · simp_rw [centeredFactorSum_succ, add_mul, ← pow_two]
      rw [integral_add hSZi hZi, ← hMrec]
      exact add_le_add hprod hZbound
    · have hsquare (ω : GaussianSeedPath) :
          (centeredFactorSum i j (n+1) ω)^2 = (S ω)^2 + 2 * (S ω * Z ω) + (Z ω)^2 := by
        rw [centeredFactorSum_succ]
        change (S ω + Z ω)^2 = _
        ring
      simp_rw [hsquare]
      rw [integral_add (f := fun ω => (S ω)^2 + 2*(S ω*Z ω)) (hSi.add (hSZi.const_mul 2)) hZi,
        integral_add hSi (hSZi.const_mul 2), integral_const_mul, Nat.cast_succ]
      have hS : (∫ ω, (S ω)^2 ∂μ) ≤ (2*r*M+C)*n := ih.2
      linarith

/-- The entry of the empirical zero-lag factor moment from n observations. -/
def gaussianSecondMomentAverage (i j : Fin 4) (n : ℕ) (ω : GaussianSeedPath) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, gaussianFactor (t.val+1) i ω * gaussianFactor (t.val+1) j ω

private theorem gaussianSecondMomentAverage_error (i j : Fin 4) {n : ℕ} (hn : 0 < n)
    (ω : GaussianSeedPath) :
    gaussianSecondMomentAverage i j n ω - stationarySecondMoment i j =
      (n : ℝ)⁻¹ * centeredFactorSum i j n ω := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold gaussianSecondMomentAverage centeredFactorSum centeredFactorProduct
  rw [Fin.sum_univ_eq_sum_range (fun k => gaussianFactor (k+1) i ω * gaussianFactor (k+1) j ω) n,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private theorem gaussianSecondMomentAverage_error_memLp (i j : Fin 4) (n : ℕ) :
    MemLp (fun ω => gaussianSecondMomentAverage i j n ω - stationarySecondMoment i j) 2 μ := by
  cases n with
  | zero => simpa only [gaussianSecondMomentAverage, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      zero_sub] using (memLp_const (-stationarySecondMoment i j) : MemLp (fun _ => _) 2 μ)
  | succ n =>
    simpa only [gaussianSecondMomentAverage_error i j (Nat.succ_pos n)] using
      (centeredFactorSum_memLp i j (n+1)).const_mul ((((n+1 : ℕ) : ℝ))⁻¹)

private theorem gaussianSecondMomentAverage_error_integrable (i j : Fin 4) (n : ℕ) :
    Integrable (fun ω => (gaussianSecondMomentAverage i j n ω - stationarySecondMoment i j)^2) μ := by
  have h := gaussianSecondMomentAverage_error_memLp i j n
  simpa only [pow_two] using (h.fun_mul h : MemLp _ 1 μ).integrable le_rfl

/-- Entrywise mean-square error of the empirical zero-lag factor moment is
bounded by a constant divided by the sample size. -/
theorem gaussianSecondMomentAverage_meanSquare_bound (i j : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (∫ ω, (gaussianSecondMomentAverage i j n ω - stationarySecondMoment i j)^2 ∂μ) ≤ C / n := by
  refine ⟨centeredFactorSumConstant i j, centeredFactorSumConstant_nonneg i j, ?_⟩
  intro n hn
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [gaussianSecondMomentAverage_error i j hn, mul_pow]
  rw [integral_const_mul]
  calc
    _ ≤ ((n : ℝ)⁻¹)^2 * (centeredFactorSumConstant i j * n) :=
      mul_le_mul_of_nonneg_left (centeredFactorSum_moment_bounds i j n).2 (sq_nonneg _)
    _ = _ := by field_simp

theorem tendstoInMeasure_of_square_error_bound {f : ℕ → GaussianSeedPath → ℝ} {c C : ℝ}
    (hi : ∀ n, Integrable (fun ω => (f n ω-c)^2) μ)
    (hC : ∀ n : ℕ, 0 < n → (∫ ω, (f n ω-c)^2 ∂μ) ≤ C / n) :
    TendstoInMeasure μ f atTop (fun _ => c) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  have hε2 : 0 < ε^2 := sq_pos_of_pos hε
  have hlim : Tendsto (fun n : ℕ => C / (n : ℝ) / ε^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).div_const (ε^2)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hsub : {ω | ε ≤ ‖f n ω-c‖} ⊆ {ω | ε^2 ≤ (f n ω-c)^2} := by
    intro ω hω
    change ε ≤ ‖f n ω-c‖ at hω
    change ε^2 ≤ (f n ω-c)^2
    rw [← sq_abs (f n ω-c)]
    exact pow_le_pow_left₀ hε.le hω 2
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (f n ω-c)) (hi n) (ε^2)
  apply (measureReal_mono hsub).trans
  exact (le_div_iff₀ hε2).mpr (by simpa only [mul_comm] using hmk.trans (hC n hn))

theorem gaussianSecondMomentAverage_tendsto (i j : Fin 4) :
    TendstoInMeasure μ (gaussianSecondMomentAverage i j) atTop (fun _ => stationarySecondMoment i j) := by
  obtain ⟨C, _, hC⟩ := gaussianSecondMomentAverage_meanSquare_bound i j
  exact tendstoInMeasure_of_square_error_bound (gaussianSecondMomentAverage_error_integrable i j) hC

theorem offDiagonalScoreVariance_tendsto (lag : Bool) :
    TendstoInMeasure μ (offDiagonalScoreVariance lag) atTop
      (fun _ => if lag then 26/25 else 11) := by
  let a : ℝ := if lag then 16/25 else 1
  let b : ℝ := if lag then 1/40 else 5/8
  let v : ℝ := if lag then 26/25 else 11
  let X (n : ℕ) (ω : GaussianSeedPath) :=
    gaussianSecondMomentAverage 1 1 n ω - stationarySecondMoment 1 1
  let Y (n : ℕ) (ω : GaussianSeedPath) :=
    gaussianSecondMomentAverage 3 3 n ω - stationarySecondMoment 3 3
  have hv : a * stationarySecondMoment 1 1 + b * stationarySecondMoment 3 3 = v := by
    cases lag <;> norm_num [a, b, v, stationarySecondMoment, stationaryVariance, autoregression, innovationVariance]
  have he (n : ℕ) (ω : GaussianSeedPath) :
      offDiagonalScoreVariance lag n ω - v = a * X n ω + b * Y n ω := by
    rw [offDiagonalScoreVariance_eq_averages, ← hv]
    simp only [X, Y, gaussianSecondMomentAverage, pow_two, a, b]
    ring
  have hi (n : ℕ) : Integrable (fun ω => (offDiagonalScoreVariance lag n ω - v)^2) μ := by
    have hX : MemLp (X n) 2 μ := gaussianSecondMomentAverage_error_memLp 1 1 n
    have hY : MemLp (Y n) 2 μ := gaussianSecondMomentAverage_error_memLp 3 3 n
    have h : MemLp (fun ω => a * X n ω + b * Y n ω) 2 μ := (hX.const_mul a).add (hY.const_mul b)
    simpa only [he, pow_two] using (h.fun_mul h : MemLp _ 1 μ).integrable le_rfl
  obtain ⟨C₁, _, h₁⟩ := gaussianSecondMomentAverage_meanSquare_bound 1 1
  obtain ⟨C₃, _, h₃⟩ := gaussianSecondMomentAverage_meanSquare_bound 3 3
  refine tendstoInMeasure_of_square_error_bound (C := 2*a^2*C₁ + 2*b^2*C₃) hi ?_
  intro n hn
  have hiX : Integrable (fun ω => (X n ω)^2) μ := gaussianSecondMomentAverage_error_integrable 1 1 n
  have hiY : Integrable (fun ω => (Y n ω)^2) μ := gaussianSecondMomentAverage_error_integrable 3 3 n
  have hXi : (∫ ω, (X n ω)^2 ∂μ) ≤ C₁/n := h₁ n hn
  have hYi : (∫ ω, (Y n ω)^2 ∂μ) ≤ C₃/n := h₃ n hn
  calc
    _ ≤ ∫ ω, 2*a^2 * (X n ω)^2 + 2*b^2 * (Y n ω)^2 ∂μ := by
      apply integral_mono (hi n) ((hiX.const_mul _).add (hiY.const_mul _))
      intro ω
      change (offDiagonalScoreVariance lag n ω - v)^2 ≤ 2*a^2*(X n ω)^2 + 2*b^2*(Y n ω)^2
      rw [he]
      nlinarith [sq_nonneg (a*X n ω - b*Y n ω)]
    _ = 2*a^2 * (∫ ω, (X n ω)^2 ∂μ) + 2*b^2 * (∫ ω, (Y n ω)^2 ∂μ) := by
      rw [integral_add (hiX.const_mul (2*a^2)) (hiY.const_mul (2*b^2))]
      simp only [integral_const_mul]
    _ ≤ 2*a^2*(C₁/n) + 2*b^2*(C₃/n) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hXi (by positivity))
        (mul_le_mul_of_nonneg_left hYi (by positivity))
    _ = _ := by ring

/-- Scalar Gaussian limit for the paper's original latent-factor scores,
with the exact variance in each lag convention. -/
theorem offDiagonalScore_tendsto (lag : Bool) :
    TendstoInDistribution (offDiagonalScore lag) atTop (id : ℝ → ℝ)
      (fun _ => μ) (gaussianReal 0 (if lag then 26/25 else 11)) := by
  refine offDiagonalScore_tendsto_of_variance lag (if lag then 26/25 else 11) ?_
  cases lag
  · simpa using offDiagonalScoreVariance_tendsto false
  · simpa using offDiagonalScoreVariance_tendsto true

/-- The paper's full eight-coordinate normalized score using the true factors. -/
def paperLatentScore (lag rightLag : Bool) (n : ℕ) (ω : GaussianSeedPath) (k : Fin 8) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ t : Fin n, ∑ r : Fin 4,
    ω (some (t.val + if lag then 2 else 1),r) *
      paperRegressor lag rightLag (fun i => gaussianFactor (t.val+1) i ω) k r

/-- The limit law of the relevant coordinate of the paper's inverse-Hessian
linearization, evaluated with true factors. Its variance agrees with the
same coordinate of the paper's sandwich covariance. -/
theorem paperLinearizedOffDiagonal_tendsto (lag rightLag : Bool) :
    TendstoInDistribution
      (fun n ω => ((paperHessian lag rightLag)⁻¹).mulVec (paperLatentScore lag rightLag n ω) 2)
      atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 (if lag then 650/289 else 11/4)) := by
  let c : ℝ := if lag then 25/17 else 1/2
  let v : ℝ≥0 := if lag then 26/25 else 11
  have hm (n : ℕ) :
      (fun ω => ((paperHessian lag rightLag)⁻¹).mulVec (paperLatentScore lag rightLag n ω) 2) =
        (fun ω => c * offDiagonalScore lag n ω) := by
    funext ω
    rw [paperInverseHessian_mulVec_offDiagonal, offDiagonalScore_eq_paper lag rightLag]
    rfl
  have hc : Continuous (fun x : ℝ => c*x) := continuous_const.mul continuous_id
  have h := (offDiagonalScore_tendsto lag).continuous_comp hc
  have hmap :
      (gaussianReal 0 v).map (fun x : ℝ => c*x) = gaussianReal 0 (if lag then 650/289 else 11/4) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    have hvar : NNReal.mk (c^2) (sq_nonneg c) * v = if lag then (650/289 : ℝ≥0) else 11/4 := by
      apply NNReal.eq
      cases lag <;> norm_num [c, v]
    rw [hvar]
  refine TendstoInDistribution.of_tendsto_charFun (fun n => ?_) aemeasurable_id fun u => ?_
  · rw [hm n]
    exact h.forall_aemeasurable n
  · rw [Measure.map_id]
    simp_rw [hm]
    have ht := h.tendsto_charFun u
    change Tendsto _ atTop (𝓝 (charFun ((gaussianReal 0 v).map (fun x : ℝ => c*x)) u)) at ht
    rw [hmap] at ht
    exact ht

end

end PoetFormal.DynamicMatrixFactor
