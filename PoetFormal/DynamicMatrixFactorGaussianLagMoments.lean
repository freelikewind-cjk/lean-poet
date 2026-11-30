import PoetFormal.DynamicMatrixFactorGaussianLLN
import Mathlib.Analysis.Matrix.Normed

/-! Consistency of the lagged factor moments with the paper's common
denominator. At each lag the new term is a martingale-difference sum. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "μ" => gaussianSeedLaw

theorem tendstoInMeasure_map_at_const {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : ℕ → GaussianSeedPath → E} {x : E} {g : E → F}
    (hX : TendstoInMeasure μ X atTop (fun _ => x)) (hg : ContinuousAt g x) :
    TendstoInMeasure μ (fun n ω => g (X n ω)) atTop (fun _ => g x) := by
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_mono ?_) (tendstoInMeasure_iff_measureReal_dist.mp hX δ hδ)
  intro ω hω
  exact le_of_not_gt fun hn => (not_lt_of_ge hω) (h hn)

theorem tendstoInMeasure_pair_at_const {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : ℕ → GaussianSeedPath → E} {Y : ℕ → GaussianSeedPath → F} {x : E} {y : F}
    (hX : TendstoInMeasure μ X atTop (fun _ => x)) (hY : TendstoInMeasure μ Y atTop (fun _ => y)) :
    TendstoInMeasure μ (fun n ω => (X n ω,Y n ω)) atTop (fun _ => (x,y)) := by
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
  have h₁ := tendstoInMeasure_iff_measureReal_dist.mp hX ε hε
  have h₂ := tendstoInMeasure_iff_measureReal_dist.mp hY ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) (by simpa only [add_zero] using h₁.add h₂)
  have hu : (μ).real ({ω | ε ≤ dist (X n ω) x} ∪ {ω | ε ≤ dist (Y n ω) y}) ≤
      (μ).real {ω | ε ≤ dist (X n ω) x} + (μ).real {ω | ε ≤ dist (Y n ω) y} :=
    measureReal_union_le _ _
  simpa only [Prod.dist_eq, le_max_iff, Set.ofPred_or] using hu

private def lagInnovationProduct (i j : Fin 4) (offset t : ℕ) (ω : GaussianSeedPath) : ℝ :=
  gaussianFactor (t+1) j ω * ω (some (t+offset+1),i)

private theorem lagInnovationProduct_memLp (i j : Fin 4) (offset t : ℕ) :
    MemLp (lagInnovationProduct i j offset t) 2 μ :=
  gaussianFactor_mul_innovation_memLp_two (t+1) (t+offset+1) j i

private theorem lagInnovationProduct_compensates {i j : Fin 4} {offset t : ℕ}
    {Y : GaussianSeedPath → ℝ} (hY : Measurable[gaussianPast (t+offset+1)] Y) :
    (∫ ω, Y ω * lagInnovationProduct i j offset t ω ∂μ) = 0 := by
  let time := t+offset+1
  let G := gaussianFactor (t+1) j
  have hG : Measurable[gaussianPast time] G :=
    (gaussianFactor_measurable_past (t+1) j).mono (gaussianPast_mono (by dsimp [time]; omega)) le_rfl
  have hX := hY.mul hG
  have h := (gaussianPast_indep_innovation hX).comp measurable_id (measurable_pi_apply i)
  have he := h.integral_fun_mul_eq_mul_integral
    (hX.mono (gaussianPast_le time) le_rfl).aestronglyMeasurable
    (measurable_pi_apply (some time,i)).aestronglyMeasurable
  simpa only [Function.comp_def, id_eq, Pi.mul_apply, innovationVector, seedMean, mul_zero, mul_assoc,
    lagInnovationProduct, G, time] using he

private theorem lagInnovationProduct_orthogonal (i j : Fin 4) (offset : ℕ) {s t : ℕ} (h : s < t) :
    (∫ ω, lagInnovationProduct i j offset s ω * lagInnovationProduct i j offset t ω ∂μ) = 0 := by
  have hF : Measurable[gaussianPast (t+offset+1)] (gaussianFactor (s+1) j) :=
    (gaussianFactor_measurable_past (s+1) j).mono (gaussianPast_mono (by omega)) le_rfl
  exact lagInnovationProduct_compensates (hF.mul (gaussianInnovationCoord_measurable_past (by omega) i))

private theorem lagInnovationProduct_second (i j : Fin 4) (offset t : ℕ) :
    (∫ ω, lagInnovationProduct i j offset t ω * lagInnovationProduct i j offset t ω ∂μ) =
      stationaryVariance j * innovationVariance i := by
  let time := t+offset+1
  let G := gaussianFactor (t+1) j
  let U := fun ω : GaussianSeedPath => ω (some time,i)
  have hG : Measurable[gaussianPast time] G :=
    (gaussianFactor_measurable_past (t+1) j).mono (gaussianPast_mono (by dsimp [time]; omega)) le_rfl
  have hGsq : Measurable[gaussianPast time] (fun ω => G ω * G ω) := hG.mul hG
  let usq (x : Fin 4 → ℝ) := x i * x i
  have husq : Measurable usq := (measurable_pi_apply i).mul (measurable_pi_apply i)
  have hind := (gaussianPast_indep_innovation hGsq).comp measurable_id husq
  have he := hind.integral_fun_mul_eq_mul_integral
    (hGsq.mono (gaussianPast_le time) le_rfl).aestronglyMeasurable
    (husq.comp (innovationVector_measurable time)).aestronglyMeasurable
  change (∫ ω, (G ω * G ω) * (U ω * U ω) ∂μ) =
    (∫ ω, G ω * G ω ∂μ) * (∫ ω, U ω * U ω ∂μ) at he
  have hg : (∫ ω, G ω * G ω ∂μ) = stationaryVariance j := by
    simpa only [G, stationarySecondMoment, ite_true] using gaussianFactor_second (t+1) j j
  have hu : (∫ ω, U ω * U ω ∂μ) = innovationVariance i := by
    simpa only [U, innovationSecondMoment, ite_true] using gaussianInnovation_second time i i
  have hp (ω : GaussianSeedPath) :
      lagInnovationProduct i j offset t ω * lagInnovationProduct i j offset t ω =
        (G ω * G ω) * (U ω * U ω) := by
    change (G ω * U ω) * (G ω * U ω) = _
    ring
  simp only [hp, he, hg, hu]

/-- Sum of the innovation-by-predictor outer products at a fixed lag. -/
def gaussianLagInnovationSum (offset n : ℕ) (ω : GaussianSeedPath) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∑ t : Fin n, lagInnovationProduct i j offset t.val ω

theorem gaussianLagInnovationSum_memLp (offset n : ℕ) (i j : Fin 4) :
    MemLp (fun ω => gaussianLagInnovationSum offset n ω i j) 2 μ :=
  memLp_finsetSum Finset.univ (fun t : Fin n => fun _ => lagInnovationProduct_memLp i j offset t.val)

theorem gaussianLagInnovationSum_second (offset n : ℕ) (i j : Fin 4) :
    (∫ ω, (gaussianLagInnovationSum offset n ω i j)^2 ∂μ) =
      (n : ℝ) * (stationaryVariance j * innovationVariance i) := by
  let D (t : Fin n) := lagInnovationProduct i j offset t.val
  have hi (s t : Fin n) : Integrable (fun ω => D s ω * D t ω) μ :=
    ((lagInnovationProduct_memLp i j offset s.val).fun_mul
      (lagInnovationProduct_memLp i j offset t.val) : MemLp _ 1 μ).integrable le_rfl
  have horth (s t : Fin n) (hne : s ≠ t) : (∫ ω, D s ω * D t ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact lagInnovationProduct_orthogonal i j offset h
    · simp_rw [mul_comm (D s _)]
      exact lagInnovationProduct_orthogonal i j offset h
  change (∫ ω, (∑ t : Fin n, D t ω)^2 ∂μ) = _
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun t _ => hi s t)]
  simp_rw [integral_finsetSum _ (fun t _ => hi _ t)]
  calc
    _ = ∑ _s : Fin n, stationaryVariance j * innovationVariance i := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun t _ h => horth s t h.symm)]
      exact lagInnovationProduct_second i j offset s.val
    _ = _ := by simp

private def lagInnovationAverage (i j : Fin 4) (offset n : ℕ) (ω : GaussianSeedPath) : ℝ :=
  (n : ℝ)⁻¹ * gaussianLagInnovationSum offset n ω i j

private theorem lagInnovationAverage_tendsto (i j : Fin 4) (offset : ℕ) :
    TendstoInMeasure μ (lagInnovationAverage i j offset) atTop (fun _ => 0) := by
  let v := stationaryVariance j * innovationVariance i
  refine tendstoInMeasure_of_square_error_bound (C := v) ?_ ?_
  · intro n
    have h : MemLp (lagInnovationAverage i j offset n) 2 μ :=
      (gaussianLagInnovationSum_memLp offset n i j).const_mul _
    simpa only [sub_zero, pow_two] using (h.fun_mul h : MemLp _ 1 μ).integrable le_rfl
  · intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [lagInnovationAverage, sub_zero, mul_pow, integral_const_mul, gaussianLagInnovationSum_second]
    apply le_of_eq
    dsimp [v]
    field_simp

private def gaussianLagAverage (lag : ℕ) (i j : Fin 4) (n : ℕ) (ω : GaussianSeedPath) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, gaussianFactor (t.val+lag+1) i ω * gaussianFactor (t.val+1) j ω

private theorem gaussianLagAverage_succ (lag : ℕ) (i j : Fin 4) (n : ℕ) (ω : GaussianSeedPath) :
    gaussianLagAverage (lag+1) i j n ω =
      autoregression i * gaussianLagAverage lag i j n ω + lagInnovationAverage i j lag n ω := by
  unfold gaussianLagAverage lagInnovationAverage
  simp only [gaussianLagInnovationSum, Matrix.of_apply]
  have he (t : Fin n) :
      gaussianFactor (t.val+(lag+1)+1) i ω * gaussianFactor (t.val+1) j ω =
        autoregression i * (gaussianFactor (t.val+lag+1) i ω * gaussianFactor (t.val+1) j ω) +
          lagInnovationProduct i j lag t.val ω := by
    rw [show t.val+(lag+1)+1 = (t.val+lag+1)+1 by omega, gaussianFactor]
    unfold lagInnovationProduct
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem gaussianLagAverage_tendsto (lag : ℕ) (i j : Fin 4) :
    TendstoInMeasure μ (gaussianLagAverage lag i j) atTop
      (fun _ => (autoregression i)^lag * stationarySecondMoment i j) := by
  induction lag with
  | zero =>
    change TendstoInMeasure μ (gaussianSecondMomentAverage i j) atTop
      (fun _ => (autoregression i)^0 * stationarySecondMoment i j)
    simpa only [pow_zero, one_mul] using gaussianSecondMomentAverage_tendsto i j
  | succ lag ih =>
    have hp := tendstoInMeasure_pair_at_const ih (lagInnovationAverage_tendsto i j lag)
    have hc : Continuous (fun z : ℝ × ℝ => autoregression i * z.1 + z.2) := by fun_prop
    have h := tendstoInMeasure_map_at_const hp hc.continuousAt
    refine TendstoInMeasure.congr (fun n => .of_forall fun ω => (gaussianLagAverage_succ lag i j n ω).symm)
      (.of_forall fun _ => ?_) h
    simp only [pow_succ, add_zero]
    ring

/-- The original common-denominator lag moment computed from the true factors. -/
def gaussianPaperLagMoment (lag T : ℕ) (ω : GaussianSeedPath) : Matrix (Fin 4) (Fin 4) ℝ :=
  paperLagMoment (fun t i => gaussianFactor t i ω) T lag

/-- The last-observation term in a common-denominator estimating residual. -/
def gaussianPaperEndpoint (s t : ℕ) (ω : GaussianSeedPath) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal autoregression * Matrix.vecMulVec (fun i => gaussianFactor s i ω)
    (fun i => gaussianFactor t i ω)

/-- The original lag moment residual evaluated at the true transition. -/
def gaussianPaperResidual (lag T : ℕ) (ω : GaussianSeedPath) : Matrix (Fin 4) (Fin 4) ℝ :=
  gaussianPaperLagMoment (lag+1) T ω - Matrix.diagonal autoregression * gaussianPaperLagMoment lag T ω

theorem gaussianPaperResidual_eq (lag m : ℕ) (ω : GaussianSeedPath) :
    gaussianPaperResidual lag (m+lag+2) ω = ((m+lag+2 : ℕ) : ℝ)⁻¹ •
      (gaussianLagInnovationSum lag (m+1) ω - gaussianPaperEndpoint (m+lag+2) (m+2) ω) := by
  unfold gaussianPaperResidual gaussianPaperLagMoment
  rw [paperLagMoment_residual]
  congr 2
  ext i j
  simp only [gaussianLagInnovationSum, Matrix.of_apply, Matrix.sum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => lagInnovationProduct i j lag t ω) (m+1)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.mulVec_diagonal,
    show t+lag+2 = (t+lag+1)+1 by omega]
  rw [gaussianFactor]
  unfold lagInnovationProduct
  ring

def gaussianGammaLag (lag : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => (autoregression i)^lag) * gaussianGammaZero

theorem gaussianGammaLag_zero : gaussianGammaLag 0 = gaussianGammaZero := by
  simp [gaussianGammaLag]

theorem gaussianGammaLag_one : gaussianGammaLag 1 = gaussianGammaOne := by
  simp [gaussianGammaLag, gaussianGammaOne]

private theorem gaussianGammaLag_entry (lag : ℕ) (i j : Fin 4) :
    gaussianGammaLag lag i j = (autoregression i)^lag * stationarySecondMoment i j := by
  rw [gaussianGammaLag, gaussianGammaZero, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j
    simp [stationarySecondMoment]
  · simp [stationarySecondMoment, Matrix.diagonal, h, Ne.symm h]

private theorem gaussianPaperLagMoment_entry (lag T : ℕ) (ω : GaussianSeedPath) (i j : Fin 4) :
    gaussianPaperLagMoment lag T ω i j =
      ((T-lag : ℕ) : ℝ) / (T : ℝ) * gaussianLagAverage lag i j (T-lag) ω := by
  unfold gaussianPaperLagMoment paperLagMoment gaussianLagAverage
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => gaussianFactor (t+lag+1) i ω * gaussianFactor (t+1) j ω) (T-lag)]
  by_cases h : T-lag = 0
  · simp [h]
  · have hcast : ((T-lag : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
    calc
      _ = ((T : ℝ)⁻¹ * (((T-lag : ℕ) : ℝ) * ((T-lag : ℕ) : ℝ)⁻¹)) *
            (∑ t ∈ Finset.range (T-lag), gaussianFactor (t+lag+1) i ω * gaussianFactor (t+1) j ω) := by
          rw [mul_inv_cancel₀ hcast, mul_one]
      _ = _ := by rw [div_eq_mul_inv]; ring

private theorem paperLagDenominator_tendsto (lag : ℕ) :
    Tendsto (fun T : ℕ => ((T-lag : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℕ => 1 - (lag : ℝ) / (T : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (lag : ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop lag, eventually_gt_atTop (0 : ℕ)] with T hT hpos
  have hc : (T : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Nat.cast_sub hT, sub_div, div_self hc]

private theorem nat_tendsto_sub_lag (lag : ℕ) :
    Tendsto (fun T : ℕ => T-lag) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (k+lag)] with T hT
  omega

private theorem paperLagDenominator_tendstoInMeasure (lag : ℕ) :
    TendstoInMeasure μ (fun T _ => ((T-lag : ℕ) : ℝ) / (T : ℝ)) atTop (fun _ => 1) :=
  tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (.of_forall fun _ => paperLagDenominator_tendsto lag)

theorem gaussianPaperLagMoment_entry_tendsto (lag : ℕ) (i j : Fin 4) :
    TendstoInMeasure μ (fun T ω => gaussianPaperLagMoment lag T ω i j) atTop
      (fun _ => gaussianGammaLag lag i j) := by
  let c := (autoregression i)^lag * stationarySecondMoment i j
  let A (T : ℕ) := ((T-lag : ℕ) : ℝ) / (T : ℝ)
  let B (T : ℕ) (ω : GaussianSeedPath) := gaussianLagAverage lag i j (T-lag) ω
  have hs : TendstoInMeasure μ B atTop (fun _ => c) :=
    (gaussianLagAverage_tendsto lag i j).comp (nat_tendsto_sub_lag lag)
  have hd : TendstoInMeasure μ (fun T _ => A T) atTop (fun _ => (1 : ℝ)) :=
    paperLagDenominator_tendstoInMeasure lag
  have hp : TendstoInMeasure μ (fun T ω => (A T,B T ω)) atTop (fun _ => (1,c)) :=
    tendstoInMeasure_pair_at_const hd hs
  have hC : Continuous (fun z : ℝ × ℝ => z.1 * z.2) := by fun_prop
  have h : TendstoInMeasure μ (fun T ω => A T * B T ω) atTop (fun _ => 1*c) :=
    tendstoInMeasure_map_at_const hp hC.continuousAt
  refine TendstoInMeasure.congr (fun n => .of_forall fun ω => ?_) (.of_forall fun _ => ?_) h
  · exact (gaussianPaperLagMoment_entry lag n ω i j).symm
  · change 1*c = gaussianGammaLag lag i j
    rw [one_mul, gaussianGammaLag_entry]

private theorem tendstoInMeasure_fin_at_const {I E : Type*} [Fintype I] [PseudoMetricSpace E]
    {X : ℕ → GaussianSeedPath → I → E} {x : I → E}
    (h : ∀ i, TendstoInMeasure μ (fun n ω => X n ω i) atTop (fun _ => x i)) :
    TendstoInMeasure μ X atTop (fun _ => x) := by
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
  have hs := tendsto_finsetSum Finset.univ (fun i : I => fun _ =>
    tendstoInMeasure_iff_measureReal_dist.mp (h i) ε hε)
  simp only [Finset.sum_const_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) hs
  let U (i : I) := {ω | ε ≤ dist (X n ω i) (x i)}
  have hsub : {ω | ε ≤ dist (X n ω) x} ⊆ ⋃ i, U i := by
    intro ω hω
    simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq]
    by_contra! hAll
    exact (not_lt_of_ge hω) ((dist_pi_lt_iff hε).mpr hAll)
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le U)

/-- All entries, hence the full matrix, converge for every fixed lag. -/
theorem gaussianPaperLagMoment_tendsto (lag : ℕ) :
    TendstoInMeasure μ (gaussianPaperLagMoment lag) atTop (fun _ => gaussianGammaLag lag) :=
  tendstoInMeasure_fin_at_const fun i =>
    tendstoInMeasure_fin_at_const fun j => gaussianPaperLagMoment_entry_tendsto lag i j

theorem gaussianGammaLag_isUnit_det (lag : ℕ) : IsUnit (gaussianGammaLag lag).det := by
  rw [gaussianGammaLag, Matrix.det_mul, Matrix.det_diagonal, isUnit_iff_ne_zero]
  apply mul_ne_zero _ (isUnit_iff_ne_zero.mp gaussianGammaZero_isUnit_det)
  apply Finset.prod_ne_zero_iff.2
  intro i _
  have ha : autoregression i ≠ 0 := by fin_cases i <;> norm_num [autoregression]
  exact pow_ne_zero lag ha

/-- The inverse in either sample objective is defined with probability
tending to one. This also holds for every other fixed lag. -/
theorem gaussianPaperLagMoment_singular_prob_tendsto (lag : ℕ) :
    Tendsto (fun T => (μ).real {ω | ¬ IsUnit (gaussianPaperLagMoment lag T ω).det}) atTop (𝓝 0) := by
  let d := (gaussianGammaLag lag).det
  have hn : d ≠ 0 := isUnit_iff_ne_zero.mp (gaussianGammaLag_isUnit_det lag)
  have hc : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det) := continuous_id.matrix_det
  have hm := tendstoInMeasure_map_at_const (gaussianPaperLagMoment_tendsto lag) hc.continuousAt
  have hlim := tendstoInMeasure_iff_measureReal_dist.mp hm |d| (abs_pos.mpr hn)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => measureReal_mono ?_) hlim
  intro ω hω
  have hz : (gaussianPaperLagMoment lag T ω).det = 0 := by
    simpa only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_ne_iff] using hω
  change |d| ≤ dist (gaussianPaperLagMoment lag T ω).det d
  rw [hz, Real.dist_eq, zero_sub, abs_neg]

/-- The actual sample weight appearing in the derivative of the paper's criterion. -/
def gaussianPaperScoreWeight (lag T : ℕ) (ω : GaussianSeedPath) : Matrix (Fin 4) (Fin 4) ℝ :=
  gaussianPaperLagMoment lag T ω * ((gaussianPaperLagMoment 0 T ω)⁻¹)ᵀ

theorem gaussianPaperScoreWeight_tendsto (lag : ℕ) :
    TendstoInMeasure μ (gaussianPaperScoreWeight lag) atTop
      (fun _ => Matrix.diagonal fun i => (autoregression i)^lag) := by
  have h₀ : TendstoInMeasure μ (gaussianPaperLagMoment 0) atTop (fun _ => gaussianGammaZero) := by
    simpa only [gaussianGammaLag_zero] using gaussianPaperLagMoment_tendsto 0
  have hp := tendstoInMeasure_pair_at_const (gaussianPaperLagMoment_tendsto lag) h₀
  let g (z : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ) := z.1 * (z.2⁻¹)ᵀ
  have hg : ContinuousAt g (gaussianGammaLag lag, gaussianGammaZero) :=
    gaussianScoreWeight_tendsto continuous_snd.continuousAt.tendsto continuous_fst.continuousAt.tendsto
  have hr : g (gaussianGammaLag lag, gaussianGammaZero) =
      Matrix.diagonal (fun i => (autoregression i)^lag) := by
    simp only [g, gaussianGammaLag, Matrix.mul_assoc, gaussianGammaZero_scoreWeight, Matrix.mul_one]
  have h := tendstoInMeasure_map_at_const hp hg
  rw [hr] at h
  exact h

end

end PoetFormal.DynamicMatrixFactor
