import PoetFormal.DCCBiasMarginalLikelihood

/-! A nonconstant GARCH(1,1) scaling of the standardized DCC bias process.
The two-sided construction keeps the same standardized shocks and target. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology MeasureTheory Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

private def marginalMultiplier (t : ℤ) (ω : SeedPath 3) (i : Fin 2) : ℝ :=
  1/4+(1/8)*(biasShockPath t ω i)^2

private theorem marginalMultiplier_bounds (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    0 ≤ marginalMultiplier t ω i ∧ marginalMultiplier t ω i ≤ 1/2 := by
  have h := biasInnovation_abs_le (copyPath t ω 0) ((ω t).2.2 1) ((ω t).2.2 2) i
  change |biasShockPath t ω i| ≤ 7/5 at h
  have hSq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hSq
  unfold marginalMultiplier
  constructor <;> nlinarith only [hSq,sq_nonneg (biasShockPath t ω i)]

private def marginalWeight (t : ℤ) (ω : SeedPath 3) (i : Fin 2) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, marginalMultiplier (t-1-(k : ℤ)) ω i

private theorem marginalWeight_bounds (t : ℤ) (ω : SeedPath 3) (i : Fin 2) (n : ℕ) :
    0 ≤ marginalWeight t ω i n ∧ marginalWeight t ω i n ≤ (1/2 : ℝ)^n := by
  constructor
  · exact Finset.prod_nonneg fun k _ => (marginalMultiplier_bounds _ _ _).1
  · calc
      _ ≤ ∏ _ ∈ Finset.range n, (1/2 : ℝ) := Finset.prod_le_prod₀
        (fun k _ => (marginalMultiplier_bounds _ _ _).1) (fun k _ => (marginalMultiplier_bounds _ _ _).2)
      _ = _ := by simp

private theorem marginalWeight_summable (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    Summable (marginalWeight t ω i) :=
  Summable.of_nonneg_of_le (fun n => (marginalWeight_bounds t ω i n).1)
    (fun n => (marginalWeight_bounds t ω i n).2) summable_geometric_two

def biasVaryingVariance (t : ℤ) (ω : SeedPath 3) (i : Fin 2) : ℝ :=
  (1/2)*∑' n : ℕ, marginalWeight t ω i n

theorem biasVaryingVariance_bounds (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    (1/2 : ℝ) ≤ biasVaryingVariance t ω i ∧ biasVaryingVariance t ω i ≤ 1 := by
  have hs := marginalWeight_summable t ω i
  have h₀ : 1 ≤ ∑' n, marginalWeight t ω i n := by
    rw [hs.tsum_eq_zero_add]
    have h : 0 ≤ ∑' n : ℕ, marginalWeight t ω i (n+1) := tsum_nonneg
      (fun n => (marginalWeight_bounds _ _ _ _).1)
    simp only [marginalWeight,Finset.range_zero,Finset.prod_empty]
    exact le_add_of_nonneg_right h
  have h₁ : ∑' n, marginalWeight t ω i n ≤ 2 := by
    refine (hs.tsum_le_tsum (fun n => (marginalWeight_bounds _ _ _ _).2) summable_geometric_two).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  unfold biasVaryingVariance
  constructor <;> linarith only [h₀,h₁]

theorem biasVaryingVariance_multiplier_recursion (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    biasVaryingVariance t ω i = 1/2+marginalMultiplier (t-1) ω i*biasVaryingVariance (t-1) ω i := by
  have h (n : ℕ) : marginalWeight t ω i (n+1) = marginalMultiplier (t-1) ω i*marginalWeight (t-1) ω i n := by
    unfold marginalWeight
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero,sub_zero,mul_comm (marginalMultiplier (t-1) ω i)]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [Nat.cast_succ]
    congr 1
    omega
  unfold biasVaryingVariance
  nth_rw 1 [(marginalWeight_summable t ω i).tsum_eq_zero_add]
  simp only [h,tsum_mul_left,show marginalWeight t ω i 0 = 1 from rfl]
  ring

private theorem biasShock_measurable_shockPast (t s : ℤ) (hs : s < t) :
    Measurable[biasShockPast t] (biasShockPath s) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le s (le_iSup_of_le (Set.mem_Iic.mpr (by omega)) le_rfl)

theorem biasVaryingVariance_measurable_past (t : ℤ) (i : Fin 2) :
    Measurable[biasShockPast t] (fun ω => biasVaryingVariance t ω i) := by
  letI : MeasurableSpace (SeedPath 3) := biasShockPast t
  change Measurable (fun ω => biasVaryingVariance t ω i)
  refine measurable_const.mul (Measurable.tsum fun n => ?_)
  refine Finset.measurable_fun_prod _ fun k _ => ?_
  have hs : t-1-(k : ℤ) < t := by omega
  have hx := (measurable_pi_apply i).comp (biasShock_measurable_shockPast t _ hs)
  exact measurable_const.add (measurable_const.mul (hx.pow_const 2))

def biasVaryingReturn (t : ℤ) (ω : SeedPath 3) (i : Fin 2) : ℝ :=
  Real.sqrt (biasVaryingVariance t ω i)*biasShockPath t ω i

theorem biasVaryingReturn_sq (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    (biasVaryingReturn t ω i)^2 = biasVaryingVariance t ω i*(biasShockPath t ω i)^2 := by
  rw [biasVaryingReturn,mul_pow,Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1/2).trans
    (biasVaryingVariance_bounds _ _ _).1)]

private theorem biasVaryingReturn_abs_le (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    |biasVaryingReturn t ω i| ≤ 7/5 := by
  have h := biasInnovation_abs_le (copyPath t ω 0) ((ω t).2.2 1) ((ω t).2.2 2) i
  change |biasShockPath t ω i| ≤ 7/5 at h
  have hs := (Real.sqrt_le_sqrt (biasVaryingVariance_bounds t ω i).2).trans_eq Real.sqrt_one
  rw [biasVaryingReturn,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul hs h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem biasVaryingVariance_garch_recursion (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    biasVaryingVariance t ω i = 1/2+(1/8)*(biasVaryingReturn (t-1) ω i)^2+
      (1/4)*biasVaryingVariance (t-1) ω i := by
  rw [biasVaryingVariance_multiplier_recursion t,biasVaryingReturn_sq,marginalMultiplier]
  ring

def biasVaryingGarchInput (ω : SeedPath 3) : MarginalGarchInputs 2 1 1 :=
  ⟨fun _ => 1/2,fun _ _ => 1/8,fun _ _ => 1/4,fun t => biasVaryingReturn t ω,fun t => biasVaryingVariance t ω⟩

theorem biasVaryingGarchInput_recursion (ω : SeedPath 3) (t : ℤ) : (biasVaryingGarchInput ω).HasRecursion t := by
  intro i
  simpa [biasVaryingGarchInput,garchLagTime,Fin.sum_univ_one] using biasVaryingVariance_garch_recursion t ω i

theorem biasVaryingGarchInput_standardized (ω : SeedPath 3) (t : ℤ) :
    standardizedMarginalShock (biasVaryingGarchInput ω) t = biasShockPath t ω := by
  funext i
  have hv := (by norm_num : (0 : ℝ) < 1/2).trans_le (biasVaryingVariance_bounds t ω i).1
  change Real.sqrt (biasVaryingVariance t ω i)*biasShockPath t ω i / Real.sqrt (biasVaryingVariance t ω i) = _
  field_simp [(Real.sqrt_pos.2 hv).ne']

theorem biasVaryingGarchInput_target_eq (n : ℕ) (ω : SeedPath 3) (c rate : ℝ) :
    standardizedResidualTarget (biasVaryingGarchInput ω) n c rate =
      standardizedResidualTarget (biasGarchInput ω) n c rate := by
  unfold standardizedResidualTarget standardizedShockTarget standardizedShockSample
  simp only [biasVaryingGarchInput_standardized,biasGarchInput_standardized]

private theorem biasShockPath_shift (t k : ℤ) (ω : SeedPath 3) :
    biasShockPath t (fun s => ω (s+k)) = biasShockPath (t+k) ω := by
  simp only [biasShockPath,copyPath_shift]

private theorem biasVaryingVariance_shift (t k : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    biasVaryingVariance t (fun s => ω (s+k)) i = biasVaryingVariance (t+k) ω i := by
  unfold biasVaryingVariance
  congr 1
  apply tsum_congr
  intro n
  unfold marginalWeight
  apply Finset.prod_congr rfl
  intro j _
  simp only [marginalMultiplier,biasShockPath_shift]
  rw [show t-1-(j : ℤ)+k = t+k-1-(j : ℤ) by omega]

theorem biasVaryingReturn_measurable (t : ℤ) : Measurable (biasVaryingReturn t) := by
  apply Measurable.of_eval
  intro i
  exact ((((biasVaryingVariance_measurable_past t i).mono
    ((biasShockPast_le t).trans (seedPast_le 3 t)) le_rfl).sqrt).mul
    ((measurable_pi_apply i).comp (biasShockPath_measurable t)))

theorem biasVaryingReturn_shift (s k : ℤ) (ω : SeedPath 3) :
    biasVaryingReturn s (fun j => ω (j+k)) = biasVaryingReturn (s+k) ω := by
  funext i
  simp only [biasVaryingReturn,biasVaryingVariance_shift,biasShockPath_shift]

theorem biasVaryingReturn_stationary : Mixing.IsStrictlyStationary biasVaryingReturn biasPathLaw := by
  intro n t k
  have h := congrArg (Measure.map (fun (ω : SeedPath 3) (i : Fin n) => biasVaryingReturn (t i) ω))
    (IIDSourceProcess.shift_law biasSeedLaw k)
  have hf : Measurable (fun (ω : SeedPath 3) (i : Fin n) => biasVaryingReturn (t i) ω) :=
    Measurable.of_eval fun i => biasVaryingReturn_measurable (t i)
  have hs : Measurable (fun (ω : SeedPath 3) j => ω (j+k)) := by fun_prop
  rw [Measure.map_map hf hs] at h
  simpa only [Function.comp_def,biasPathLaw,biasVaryingReturn_shift] using h

abbrev biasVaryingReturnPast (t : ℤ) : MeasurableSpace (SeedPath 3) :=
  Mixing.pastSigma biasVaryingReturn (t-1)

private theorem biasShockPast_mono {s t : ℤ} (h : s ≤ t) : biasShockPast s ≤ biasShockPast t := by
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  have hjt : j ∈ Set.Iic (t-1) := Set.mem_Iic.mpr ((Set.mem_Iic.mp hj).trans (sub_le_sub_right h 1))
  exact le_iSup_of_le j (le_iSup_of_le hjt le_rfl)

private theorem biasVaryingReturnPast_le (t : ℤ) : biasVaryingReturnPast t ≤ biasShockPast t := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have hst : s < t := by change s ≤ t-1 at hs; omega
  apply Measurable.comap_le
  letI : MeasurableSpace (SeedPath 3) := biasShockPast t
  change Measurable (biasVaryingReturn s)
  apply Measurable.of_eval
  intro i
  exact (((biasVaryingVariance_measurable_past s i).mono (biasShockPast_mono hst.le) le_rfl).sqrt).mul
    ((measurable_pi_apply i).comp (biasShock_measurable_shockPast t s hst))

private def observedVarianceTerm (t : ℤ) (ω : SeedPath 3) (i : Fin 2) (n : ℕ) : ℝ :=
  (1/4 : ℝ)^n*(1/2+(1/8)*(biasVaryingReturn (t-1-(n : ℤ)) ω i)^2)

private theorem observedVarianceTerm_bounds (t : ℤ) (ω : SeedPath 3) (i : Fin 2) (n : ℕ) :
    0 ≤ observedVarianceTerm t ω i n ∧ observedVarianceTerm t ω i n ≤ (1/4 : ℝ)^n := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (biasVaryingReturn_abs_le (t-1-(n : ℤ)) ω i) 2
  rw [sq_abs] at h
  unfold observedVarianceTerm
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_one _)⟩
  linarith only [h]

private theorem observedVarianceTerm_summable (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    Summable (observedVarianceTerm t ω i) :=
  Summable.of_nonneg_of_le (fun n => (observedVarianceTerm_bounds t ω i n).1)
    (fun n => (observedVarianceTerm_bounds t ω i n).2)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem biasVaryingVariance_observed_series (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    biasVaryingVariance t ω i = ∑' n, observedVarianceTerm t ω i n := by
  let F (s : ℤ) := ∑' n, observedVarianceTerm s ω i n
  have hBound (s : ℤ) : 0 ≤ F s ∧ F s ≤ 4/3 := by
    refine ⟨tsum_nonneg (fun n => (observedVarianceTerm_bounds s ω i n).1),?_⟩
    refine ((observedVarianceTerm_summable s ω i).tsum_le_tsum
      (fun n => (observedVarianceTerm_bounds s ω i n).2)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
    norm_num
  have hRec (s : ℤ) : F s = 1/2+(1/8)*(biasVaryingReturn (s-1) ω i)^2+(1/4)*F (s-1) := by
    have h (n : ℕ) : observedVarianceTerm s ω i (n+1) = (1/4)*observedVarianceTerm (s-1) ω i n := by
      unfold observedVarianceTerm
      rw [Nat.cast_succ,show s-1-((n : ℤ)+1) = s-1-1-(n : ℤ) by omega,pow_succ]
      ring
    dsimp only [F]
    nth_rw 1 [(observedVarianceTerm_summable s ω i).tsum_eq_zero_add]
    simp only [h,tsum_mul_left]
    simp only [observedVarianceTerm,pow_zero,Nat.cast_zero,sub_zero,one_mul]
  have hDiff (s : ℤ) : biasVaryingVariance s ω i-F s =
      (1/4)*(biasVaryingVariance (s-1) ω i-F (s-1)) := by
    rw [biasVaryingVariance_garch_recursion s,hRec s]
    ring
  have hClose (n : ℕ) (s : ℤ) : |biasVaryingVariance s ω i-F s| ≤ 3*(1/4 : ℝ)^n := by
    induction n generalizing s with
    | zero =>
      simp only [pow_zero,mul_one]
      rw [abs_le]
      have hb := hBound s
      have hv := biasVaryingVariance_bounds s ω i
      constructor <;> linarith only [hb.1,hb.2,hv.1,hv.2]
    | succ n ih =>
      rw [hDiff s,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4),pow_succ]
      exact (mul_le_mul_of_nonneg_left (ih (s-1)) (by norm_num)).trans_eq (by ring)
  have hLim : Tendsto (fun n : ℕ => 3*(1/4 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num))
  have h := abs_le.mp (ge_of_tendsto hLim (Eventually.of_forall fun n => hClose n t))
  change biasVaryingVariance t ω i = F t
  linarith only [h.1,h.2]

private theorem biasVaryingReturn_measurable_returnPast (t s : ℤ) (hs : s < t) :
    Measurable[biasVaryingReturnPast t] (biasVaryingReturn s) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le s (le_iSup_of_le (Set.mem_Iic.mpr (by omega)) le_rfl)

theorem biasVaryingVariance_measurable_returnPast (t s : ℤ) (hs : s ≤ t) (i : Fin 2) :
    Measurable[biasVaryingReturnPast t] (fun ω => biasVaryingVariance s ω i) := by
  letI : MeasurableSpace (SeedPath 3) := biasVaryingReturnPast t
  change Measurable (fun ω => biasVaryingVariance s ω i)
  simp_rw [biasVaryingVariance_observed_series s]
  apply Measurable.tsum
  intro n
  have hj : s-1-(n : ℤ) < t := by omega
  have h := (measurable_pi_apply i).comp (biasVaryingReturn_measurable_returnPast t _ hj)
  exact measurable_const.mul (measurable_const.add (measurable_const.mul (h.pow_const 2)))

theorem biasVaryingReturnPast_eq (t : ℤ) : biasVaryingReturnPast t = biasShockPast t := by
  refine le_antisymm (biasVaryingReturnPast_le t) ?_
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have hst : s < t := by change s ≤ t-1 at hs; omega
  apply Measurable.comap_le
  letI : MeasurableSpace (SeedPath 3) := biasVaryingReturnPast t
  change Measurable (biasShockPath s)
  apply Measurable.of_eval
  intro i
  have hEq (ω : SeedPath 3) : biasShockPath s ω i =
      biasVaryingReturn s ω i / Real.sqrt (biasVaryingVariance s ω i) := by
    simpa only [standardizedMarginalShock,MarginalGarchInputs.stdev,biasVaryingGarchInput] using
      (congrFun (biasVaryingGarchInput_standardized ω s) i).symm
  simp_rw [hEq]
  exact ((measurable_pi_apply i).comp (biasVaryingReturn_measurable_returnPast t s hst)).div
    ((biasVaryingVariance_measurable_returnPast t s hst.le i).sqrt)

private theorem biasShock_abs_le (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    |biasShockPath t ω i| ≤ 7/5 := biasInnovation_abs_le _ _ _ _

private theorem integrable_bounded {f : SeedPath 3 → ℝ} (h : Measurable f) {K : ℝ}
    (hB : ∀ ω, |f ω| ≤ K) : Integrable f biasPathLaw :=
  (integrable_const K).mono' h.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hB ω)

private theorem biasVaryingStdev_bounds (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    Real.sqrt (1/2 : ℝ) ≤ Real.sqrt (biasVaryingVariance t ω i) ∧
      Real.sqrt (biasVaryingVariance t ω i) ≤ 1 :=
  ⟨Real.sqrt_le_sqrt (biasVaryingVariance_bounds t ω i).1,
    (Real.sqrt_le_sqrt (biasVaryingVariance_bounds t ω i).2).trans_eq Real.sqrt_one⟩

def biasVaryingCovariance (t : ℤ) (ω : SeedPath 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  conditionalCovariance (fun i => Real.sqrt (biasVaryingVariance t ω i))
    ((17/24 : ℝ) • biasDccTarget (1/8) + (7/24 : ℝ) •
      Matrix.vecMulVec (biasShockPath (t-1) ω) (biasShockPath (t-1) ω))

theorem biasVaryingCovariance_apply (t : ℤ) (ω : SeedPath 3) (i j : Fin 2) :
    biasVaryingCovariance t ω i j =
      Real.sqrt (biasVaryingVariance t ω i)*Real.sqrt (biasVaryingVariance t ω j)*biasTrueCovariance t ω i j := by
  simp only [biasVaryingCovariance,biasTrueCovariance,biasStepCovariance,conditionalCovariance,
    diagonalScale,Matrix.mul_diagonal,Matrix.diagonal_mul,div_eq_mul_inv,one_mul]
  ring

theorem biasVaryingReturn_condMean (t : ℤ) (i : Fin 2) :
    biasPathLaw[(fun ω => biasVaryingReturn t ω i) | biasVaryingReturnPast t] =ᵐ[biasPathLaw]
      fun _ => (0 : ℝ) := by
  rw [biasVaryingReturnPast_eq]
  let f (ω : SeedPath 3) := Real.sqrt (biasVaryingVariance t ω i)
  let g (ω : SeedPath 3) := biasShockPath t ω i
  have hf : Measurable[biasShockPast t] f := (biasVaryingVariance_measurable_past t i).sqrt
  have hg : Integrable g biasPathLaw := integrable_bounded
    ((measurable_pi_apply i).comp (biasShockPath_measurable t)) (fun ω => biasShock_abs_le t ω i)
  have h := condExp_stronglyMeasurable_mul_of_bound ((biasShockPast_le t).trans (seedPast_le 3 t))
    hf.stronglyMeasurable hg 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (biasVaryingStdev_bounds t ω i).2)
  change biasPathLaw[f*g | biasShockPast t] =ᵐ[biasPathLaw] _
  filter_upwards [h,biasShock_condMean t i] with ω ho hm
  change biasPathLaw[f*g | biasShockPast t] ω = f ω*biasPathLaw[g | biasShockPast t] ω at ho
  change biasPathLaw[g | biasShockPast t] ω = 0 at hm
  rw [ho,hm,mul_zero]

set_option maxHeartbeats 600000 in
theorem biasVaryingReturn_condCovariance (t : ℤ) (i j : Fin 2) :
    biasPathLaw[(fun ω => biasVaryingReturn t ω i*biasVaryingReturn t ω j) | biasVaryingReturnPast t]
      =ᵐ[biasPathLaw] fun ω => biasVaryingCovariance t ω i j := by
  rw [biasVaryingReturnPast_eq]
  let f (ω : SeedPath 3) := Real.sqrt (biasVaryingVariance t ω i)*Real.sqrt (biasVaryingVariance t ω j)
  let g (ω : SeedPath 3) := biasShockPath t ω i*biasShockPath t ω j
  have hf : Measurable[biasShockPast t] f := (biasVaryingVariance_measurable_past t i).sqrt.mul
    (biasVaryingVariance_measurable_past t j).sqrt
  have hg : Integrable g biasPathLaw := integrable_bounded
    (((measurable_pi_apply i).comp (biasShockPath_measurable t)).mul
      ((measurable_pi_apply j).comp (biasShockPath_measurable t))) (fun ω => by
        change |biasShockPath t ω i*biasShockPath t ω j| ≤ (7/5)*(7/5)
        rw [abs_mul]
        exact mul_le_mul (biasShock_abs_le t ω i) (biasShock_abs_le t ω j) (abs_nonneg _) (by norm_num))
  have hBound (ω : SeedPath 3) : ‖f ω‖ ≤ 1 := by
    change |Real.sqrt (biasVaryingVariance t ω i)*Real.sqrt (biasVaryingVariance t ω j)| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (biasVaryingStdev_bounds t ω i).2 (biasVaryingStdev_bounds t ω j).2
      (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h := condExp_stronglyMeasurable_mul_of_bound ((biasShockPast_le t).trans (seedPast_le 3 t))
    hf.stronglyMeasurable hg 1 (Eventually.of_forall hBound)
  have he : (fun ω => biasVaryingReturn t ω i*biasVaryingReturn t ω j) = f*g := by
    funext ω
    simp only [biasVaryingReturn,Pi.mul_apply,f,g]
    ring
  rw [he]
  filter_upwards [h,biasShock_condCovariance t i j] with ω ho hm
  change biasPathLaw[f*g | biasShockPast t] ω = f ω*biasPathLaw[g | biasShockPast t] ω at ho
  change biasPathLaw[g | biasShockPast t] ω = biasTrueCovariance t ω i j at hm
  rw [ho,hm,biasVaryingCovariance_apply]

theorem biasVaryingCovariance_diagonal (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    biasVaryingCovariance t ω i i = biasVaryingVariance t ω i := by
  rw [biasVaryingCovariance_apply,biasTrueCovariance_apply,ite_eq_left rfl,mul_one,← sq,
    Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1/2).trans (biasVaryingVariance_bounds _ _ _).1)]

private theorem coefficient_zero_of_predictable_square (t : ℤ) (i : Fin 2) (c : ℝ)
    (f : SeedPath 3 → ℝ) (hf : Measurable[seedPast 3 t] f) (hfi : Integrable f biasPathLaw)
    (hEq : (fun ω => c*(biasShockPath t ω i)^2) =ᵐ[biasPathLaw] f) : c = 0 := by
  let Y (ω : SeedPath 3) := biasShockPath t ω i*biasShockPath t ω i
  have hY : biasPathLaw[Y | seedPast 3 t] =ᵐ[biasPathLaw] fun _ => (1 : ℝ) :=
    biasShock_diagonal_condSecond t i
  have hL : biasPathLaw[c • Y | seedPast 3 t] =ᵐ[biasPathLaw] fun _ => c := by
    refine (condExp_smul c Y (seedPast 3 t)).trans ?_
    filter_upwards [hY] with ω hw
    change c*biasPathLaw[Y | seedPast 3 t] ω = c
    rw [hw,mul_one]
  have hEq' : (c • Y) =ᵐ[biasPathLaw] f := hEq.mono fun ω hw => by
    simpa only [Y,Pi.smul_apply,smul_eq_mul,← sq] using hw
  have hFP : biasPathLaw[f | seedPast 3 t] = f :=
    condExp_of_stronglyMeasurable (seedPast_le 3 t) hf.stronglyMeasurable hfi
  have hFC := (condExp_congr_ae (m := seedPast 3 t) hEq').symm.trans hL
  rw [hFP] at hFC
  obtain ⟨ω,hω⟩ := (hEq.trans hFC).exists
  have he : c*((biasShockPath t ω i)^2-1) = 0 := by linarith only [hω]
  have hn : (biasShockPath t ω i)^2-1 ≠ 0 := by
    intro hz
    have h := biasMarginalSquared_centered_abs t ω i
    rw [hz,abs_zero] at h
    norm_num at h
  exact (mul_eq_zero.mp he).resolve_right hn

private theorem affine_inverse_variance_predictable (t : ℤ) (i : Fin 2) (a b : ℝ) :
    Measurable[seedPast 3 t] (fun ω => a/biasVaryingVariance t ω i+b) ∧
      Integrable (fun ω => a/biasVaryingVariance t ω i+b) biasPathLaw := by
  have hV := (biasVaryingVariance_measurable_past t i).mono (biasShockPast_le t) le_rfl
  have hM : Measurable[seedPast 3 t] (fun ω => a/biasVaryingVariance t ω i+b) :=
    (measurable_const.div hV).add_const _
  refine ⟨hM,integrable_bounded (hM.mono (seedPast_le 3 t) le_rfl) (K := |a|/(1/2)+|b|) fun ω => ?_⟩
  have h := (biasVaryingVariance_bounds t ω i).1
  have hp := (by norm_num : (0 : ℝ) < 1/2).trans_le h
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h

theorem biasVaryingVariance_not_ae_constant (t : ℤ) (i : Fin 2) (c : ℝ) :
    ¬ (fun ω => biasVaryingVariance t ω i) =ᵐ[biasPathLaw] (fun _ => c) := by
  intro hc
  obtain ⟨hf,hfi⟩ := affine_inverse_variance_predictable (t-1) i (c-1/2) (-1/4)
  have h : (1/8 : ℝ) = 0 := coefficient_zero_of_predictable_square (t-1) i (1/8)
    (fun ω => (c-1/2)/biasVaryingVariance (t-1) ω i+(-1/4)) hf hfi (by
      filter_upwards [hc] with ω hω
      let v := biasVaryingVariance (t-1) ω i
      have hp : 0 < v := (by norm_num : (0 : ℝ) < 1/2).trans_le (biasVaryingVariance_bounds _ _ _).1
      have hRec := biasVaryingVariance_multiplier_recursion t ω i
      rw [show biasVaryingVariance t ω i = c from hω,marginalMultiplier] at hRec
      change c = 1/2+(1/4+(1/8)*(biasShockPath (t-1) ω i)^2)*v at hRec
      change (1/8)*(biasShockPath (t-1) ω i)^2 = (c-1/2)/v+(-1/4)
      calc
        _ = ((c-1/2)+(-1/4)*v)/v := by
          apply (eq_div_iff hp.ne').2
          linear_combination -hRec
        _ = _ := by rw [add_div,mul_div_cancel_right₀ _ hp.ne'])
  norm_num at h

set_option maxHeartbeats 600000 in
/-- The interior GARCH coefficients are uniquely determined by the true
predictable variance process and the observed returns. -/
theorem biasVaryingGarch_parameters_identified (i : Fin 2) (intercept α β : ℝ)
    (hRec : ∀ t : ℤ, ∀ᵐ ω ∂biasPathLaw,
      biasVaryingVariance (t+1) ω i = intercept+α*(biasVaryingReturn t ω i)^2+β*biasVaryingVariance t ω i) :
    intercept = 1/2 ∧ α = 1/8 ∧ β = 1/4 := by
  have hTrue (t : ℤ) (ω : SeedPath 3) : biasVaryingVariance (t+1) ω i =
      1/2+(1/8)*(biasVaryingReturn t ω i)^2+(1/4)*biasVaryingVariance t ω i := by
    simpa only [add_sub_cancel_right] using biasVaryingVariance_garch_recursion (t+1) ω i
  let H (ω : SeedPath 3) := biasVaryingVariance 0 ω i
  let f (ω : SeedPath 3) := (1/2-intercept)/H ω+(1/4-β)
  obtain ⟨hFP,hFI⟩ : Measurable[seedPast 3 0] f ∧ Integrable f biasPathLaw :=
    affine_inverse_variance_predictable 0 i (1/2-intercept) (1/4-β)
  have hA : α = 1/8 := sub_eq_zero.mp (coefficient_zero_of_predictable_square 0 i (α-1/8) f hFP hFI (by
    filter_upwards [hRec 0] with ω h
    have ht := hTrue 0 ω
    rw [biasVaryingReturn_sq] at h ht
    have hp : 0 < H ω := (by norm_num : (0 : ℝ) < 1/2).trans_le (biasVaryingVariance_bounds 0 ω i).1
    change (α-1/8)*(biasShockPath 0 ω i)^2 = (1/2-intercept)/H ω+(1/4-β)
    change biasVaryingVariance (0+1) ω i = intercept+α*(H ω*(biasShockPath 0 ω i)^2)+β*H ω at h
    change biasVaryingVariance (0+1) ω i = 1/2+(1/8)*(H ω*(biasShockPath 0 ω i)^2)+(1/4)*H ω at ht
    have hNum : (α-1/8)*(H ω*(biasShockPath 0 ω i)^2) =
        (1/2-intercept)+(1/4-β)*H ω := by
      linear_combination ht - h
    calc
      _ = ((α-1/8)*(H ω*(biasShockPath 0 ω i)^2))/H ω := by field_simp [hp.ne']
      _ = ((1/2-intercept)+(1/4-β)*H ω)/H ω := by rw [hNum]
      _ = _ := by rw [add_div,mul_div_cancel_right₀ _ hp.ne']))
  have hLinear (t : ℤ) : ∀ᵐ ω ∂biasPathLaw,
      (β-1/4)*biasVaryingVariance t ω i = 1/2-intercept := by
    filter_upwards [hRec t] with ω h
    have ht := hTrue t ω
    rw [hA] at h
    linarith only [h,ht]
  have hB : β = 1/4 := by
    by_contra hNe
    let c := (1/2-intercept)/(β-1/4)
    have hc (t : ℤ) : ∀ᵐ ω ∂biasPathLaw, biasVaryingVariance t ω i = c := by
      filter_upwards [hLinear t] with ω hw
      exact (eq_div_iff (sub_ne_zero.mpr hNe)).2 (by rwa [mul_comm])
    exact biasVaryingVariance_not_ae_constant 0 i c (hc 0)
  obtain ⟨_,h⟩ := (hLinear 0).exists
  refine ⟨?_,hA,hB⟩
  rw [hB,sub_self,zero_mul] at h
  linarith only [h]

set_option maxHeartbeats 650000 in
/-- The population Gaussian loss for the observed returns quantitatively
identifies the nonconstant predictable variance. -/
theorem biasVaryingGaussianRisk_controls_sq_error (t : ℤ) (i : Fin 2)
    (H : SeedPath 3 → ℝ) {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M)
    (hPast : Measurable[biasVaryingReturnPast t] H) (hBounds : ∀ ω, m ≤ H ω ∧ H ω ≤ M) :
    (∫ ω, (H ω-biasVaryingVariance t ω i)^2 ∂biasPathLaw) ≤
      16*M^2*(∫ ω, (Real.log (H ω)+(biasVaryingReturn t ω i)^2/H ω) -
        (Real.log (biasVaryingVariance t ω i)+(biasVaryingReturn t ω i)^2/biasVaryingVariance t ω i) ∂biasPathLaw) := by
  let V (ω : SeedPath 3) := biasVaryingVariance t ω i
  let R (ω : SeedPath 3) := H ω/V ω
  let Z (ω : SeedPath 3) := (biasShockPath t ω i)^2
  let L (ω : SeedPath 3) := Real.log (R ω)+Z ω/R ω
  have hV (ω : SeedPath 3) : (1/2 : ℝ) ≤ V ω ∧ V ω ≤ 1 := biasVaryingVariance_bounds t ω i
  have hp (ω : SeedPath 3) : 0 < V ω := (by norm_num : (0 : ℝ) < 1/2).trans_le (hV ω).1
  have hH (ω : SeedPath 3) : 0 < H ω := hm.trans_le (hBounds ω).1
  have hb (ω : SeedPath 3) : m ≤ R ω ∧ R ω ≤ 2*M := by
    refine ⟨(le_div_iff₀ (hp ω)).2 ?_,(div_le_iff₀ (hp ω)).2 ?_⟩
    · exact (mul_le_of_le_one_right hm.le (hV ω).2).trans (hBounds ω).1
    · exact (hBounds ω).2.trans ((show M = 2*M*(1/2 : ℝ) by ring).le.trans
        (mul_le_mul_of_nonneg_left (hV ω).1 (by positivity)))
  have hPastV : Measurable[biasVaryingReturnPast t] V := biasVaryingVariance_measurable_returnPast t t le_rfl i
  have hReturn_le := (biasVaryingReturnPast_le t).trans (biasShockPast_le t)
  have hAmbient := hReturn_le.trans (seedPast_le 3 t)
  have hRpast : Measurable[seedPast 3 t] R := (hPast.div hPastV).mono hReturn_le le_rfl
  have hR : Measurable R := hRpast.mono (seedPast_le 3 t) le_rfl
  have hZ : Measurable Z := ((measurable_pi_apply i).comp (biasShockPath_measurable t)).pow_const 2
  have hZb (ω : SeedPath 3) : |Z ω| ≤ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (biasShock_abs_le t ω i) 2
    rw [sq_abs] at h
    dsimp [Z]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact h.trans (by norm_num)
  have hZi := integrable_bounded hZ hZb
  have hL : Integrable L biasPathLaw := integrable_bounded (hR.log.add (hZ.div hR))
    (K := max |Real.log m| |Real.log (2*M)|+2/m) fun ω => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hl := Real.log_le_log hm (hb ω).1
      have hu := Real.log_le_log (hm.trans_le (hb ω).1) (hb ω).2
      exact abs_le.mpr ⟨by linarith only [hl,neg_abs_le (Real.log m),le_max_left |Real.log m| |Real.log (2*M)|],
        hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    · rw [abs_div,abs_of_pos (hm.trans_le (hb ω).1)]
      exact ((div_le_div_iff_of_pos_right (hm.trans_le (hb ω).1)).2 (hZb ω)).trans
        (div_le_div_of_nonneg_left (by norm_num) hm (hb ω).1)
  have hZm : (∫ ω, Z ω ∂biasPathLaw) = 1 := by
    have h := integral_congr_ae (biasShock_diagonal_condSecond t i)
    rw [integral_condExp (seedPast_le 3 t),integral_const] at h
    simpa [Z,sq] using h
  have hPoint (ω : SeedPath 3) : (Real.log (H ω)+(biasVaryingReturn t ω i)^2/H ω)-
      (Real.log (V ω)+(biasVaryingReturn t ω i)^2/V ω) = L ω-Z ω := by
    rw [biasVaryingReturn_sq]
    change (Real.log (H ω)+V ω*Z ω/H ω)-(Real.log (V ω)+V ω*Z ω/V ω) =
      Real.log (H ω/V ω)+Z ω/(H ω/V ω)-Z ω
    rw [Real.log_div (hH ω).ne' (hp ω).ne']
    field_simp [(hH ω).ne',(hp ω).ne']
    ring
  have hRi : Integrable (fun ω => (R ω-1)^2) biasPathLaw :=
    integrable_bounded ((hR.sub_const _).pow_const _) (K := (2*M+1)^2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (abs_sub _ _).trans (by rw [abs_of_pos (hm.trans_le (hb ω).1),abs_one]; linarith only [(hb ω).2])
  have hHi : Integrable (fun ω => (H ω-V ω)^2) biasPathLaw :=
    integrable_bounded (((hPast.mono hAmbient le_rfl).sub (hPastV.mono hAmbient le_rfl)).pow_const _)
      (K := (M+1)^2) fun ω => by
        rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        exact (abs_sub _ _).trans (by rw [abs_of_pos (hH ω),abs_of_pos (hp ω)]; linarith only [(hBounds ω).2,(hV ω).2])
  have hLe (ω : SeedPath 3) : (H ω-V ω)^2 ≤ (R ω-1)^2 := by
    have he : H ω-V ω = V ω*(R ω-1) := by
      dsimp only [R]
      field_simp [(hp ω).ne']
    rw [he,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by have h := pow_le_pow_left₀ (hp ω).le (hV ω).2 2; simpa only [one_pow] using h)
  have hLoss := biasMarginalGaussianRisk_controls_sq_error t i R hm (show 1 ≤ 2*M by linarith only [hM]) hRpast hb
  change (∫ ω, (H ω-V ω)^2 ∂biasPathLaw) ≤
    16*M^2*(∫ ω, (Real.log (H ω)+(biasVaryingReturn t ω i)^2/H ω) -
      (Real.log (V ω)+(biasVaryingReturn t ω i)^2/V ω) ∂biasPathLaw)
  simp_rw [hPoint]
  rw [integral_sub hL hZi,hZm]
  calc
    _ ≤ ∫ ω, (R ω-1)^2 ∂biasPathLaw := integral_mono hHi hRi hLe
    _ ≤ 4*(2*M)^2*((∫ ω, L ω ∂biasPathLaw)-1) := hLoss
    _ = _ := by ring

end
end PoetFormal.DCC
