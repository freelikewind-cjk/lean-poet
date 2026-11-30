import PoetFormal.DynamicMatrixFactorMinimizers

/-! Probability bounds for the estimating equations of the two weighted
projection estimators. The probability space may vary with sample size. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

def BoundedInProbability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
    (P n).real {ω | M < |X n ω|} ≤ δ

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Moments" => M₄ × M₄ × M₄
local notation "Fit" => Moments × (M₂ × M₂)

private theorem frobenius_le_four_of_entry_le (A : M₄) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, |A i j| ≤ a) : ‖A‖ ≤ 4*a := by
  have hs : matrixEntrySquareSum A ≤ 16*a^2 := by
    calc
      _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, a^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = _ := by simp; ring
  rw [← matrixFrobenius_sq, matrixFrobenius_eq_norm] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [hs])

private theorem frobenius_tails_tendsto_of_entry_tails
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (P : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)]
    (X : ∀ T, Ω T → M₄)
    (hX : ∀ a > (0 : ℝ), Tendsto (fun T => (P T).real {ω | ∃ i j, a < |X T ω i j|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P T).real {ω | ε ≤ ‖X T ω‖}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => measureReal_mono (μ := P T) ?_)
    (hX (ε/8) (by positivity))
  intro ω hω
  change ε ≤ ‖X T ω‖ at hω
  simp only [Set.mem_ofPred_eq]
  by_contra! h
  linarith only [frobenius_le_four_of_entry_le (X T ω) (a := ε/8) (by positivity) h,hω,hε]

private theorem sqrt_mul_inv_nat {T : ℕ} (hT : 0 < T) :
    Real.sqrt T * (T : ℝ)⁻¹ = (Real.sqrt T)⁻¹ := by
  have hp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hp
  field_simp [hp.ne', hs.ne']
  nlinarith only [Real.sq_sqrt hp.le]

private theorem gaussianLagInnovationSum_sqrtTail (lag n : ℕ) {T : ℕ}
    (hT : 0 < T) (hn : n ≤ T) (i j : Fin 4) {a : ℝ} (ha : 0 < a) :
    gaussianSeedLaw.real {ω | a < |(Real.sqrt T)⁻¹ * gaussianLagInnovationSum lag n ω i j|} ≤
      256/a^2 := by
  let X (ω : GaussianSeedPath) := (Real.sqrt T)⁻¹ * gaussianLagInnovationSum lag n ω i j
  have hX : MemLp X 2 gaussianSeedLaw := (gaussianLagInnovationSum_memLp lag n i j).const_mul _
  have hv : stationaryVariance j * innovationVariance i ≤ 256 := by
    fin_cases i <;> fin_cases j <;> norm_num [stationaryVariance, innovationVariance, autoregression]
  have hi : 0 ≤ innovationVariance i := by fin_cases i <;> norm_num [innovationVariance]
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn' : (n : ℝ) / T ≤ 1 := (div_le_one hT').mpr (Nat.cast_le.mpr hn)
  refine square_moment_abs_tail gaussianSeedLaw X ha ?_ ?_
  · simpa only [pow_two] using (hX.fun_mul hX : MemLp _ 1 gaussianSeedLaw).integrable le_rfl
  · simp only [X, mul_pow, integral_const_mul, gaussianLagInnovationSum_second, inv_pow,
      Real.sq_sqrt hT'.le]
    calc
      _ = ((n : ℝ) / T) * (stationaryVariance j * innovationVariance i) := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ 1 * (stationaryVariance j * innovationVariance i) :=
        mul_le_mul_of_nonneg_right hn' (mul_nonneg (stationaryVariance_pos j).le hi)
      _ ≤ _ := by simpa only [one_mul] using hv

theorem gaussianPaperResidual_entry_sqrtTail (lag : ℕ) {T : ℕ} (hT : lag+2 ≤ T)
    (i j : Fin 4) {a : ℝ} (ha : 1 ≤ a) :
    gaussianSeedLaw.real {ω | a < |Real.sqrt T * gaussianPaperResidual lag T ω i j|} ≤ 1056/a := by
  have hpos : 0 < T := by omega
  let m := T-(lag+2)
  have hm : T = m+lag+2 := by dsimp [m]; omega
  let X (ω : GaussianSeedPath) := (Real.sqrt T)⁻¹ * gaussianLagInnovationSum lag (m+1) ω i j
  let Z (ω : GaussianSeedPath) :=
    Real.sqrt T * ((T : ℝ)⁻¹ • gaussianPaperEndpoint T (m+2) ω) i j
  have he (ω : GaussianSeedPath) : Real.sqrt T * gaussianPaperResidual lag T ω i j = X ω-Z ω := by
    have h := gaussianPaperResidual_eq lag m ω
    rw [← hm] at h
    rw [h]
    simp only [X, Z, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub, ← mul_assoc]
    rw [sqrt_mul_inv_nat hpos]
  have ha' : 0 < a/2 := by linarith
  have hX := gaussianLagInnovationSum_sqrtTail lag (m+1) hpos (by omega) i j ha'
  have hZ : gaussianSeedLaw.real {ω | a/2 ≤ |Z ω|} ≤ 16/((a/2)*Real.sqrt T) := by
    simpa only [Z, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), gaussianPaperEndpoint] using
      gaussianLagEndpoint_sqrtTail T (m+2) hpos i j ha'
  have hsub : {ω | a < |Real.sqrt T * gaussianPaperResidual lag T ω i j|} ⊆
      {ω | a/2 < |X ω|} ∪ {ω | a/2 ≤ |Z ω|} := by
    intro ω hω
    change a < |Real.sqrt T * gaussianPaperResidual lag T ω i j| at hω
    rw [he ω] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! h
    linarith only [hω, abs_sub (X ω) (Z ω), h.1, h.2]
  have hsa : (1 : ℝ) ≤ Real.sqrt T := by
    have hc : (1 : ℝ) ≤ T := by exact_mod_cast hpos
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hc
  have hap : 0 < a := zero_lt_one.trans_le ha
  calc
    _ ≤ gaussianSeedLaw.real {ω | a/2 < |X ω|} + gaussianSeedLaw.real {ω | a/2 ≤ |Z ω|} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 256/(a/2)^2 + 16/((a/2)*Real.sqrt T) := add_le_add hX hZ
    _ = 1024/a^2 + 32/(a*Real.sqrt T) := by ring
    _ ≤ 1024/a + 32/a := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (by norm_num) hap (by nlinarith only [ha, sq_nonneg (a-1)])
      · exact div_le_div_of_nonneg_left (by norm_num) hap (le_mul_of_one_le_right hap.le hsa)
    _ = _ := by ring

/-- Summing the sixteen entry tails controls the Frobenius norm of the
original estimating residual, including its last-observation term. -/
theorem gaussianPaperResidual_sqrtTail (lag : ℕ) {T : ℕ} (hT : lag+2 ≤ T)
    {a : ℝ} (ha : 1 ≤ a) :
    gaussianSeedLaw.real {ω | 4*a < Real.sqrt T * ‖gaussianPaperResidual lag T ω‖} ≤ 16896/a := by
  let A (ω : GaussianSeedPath) := Real.sqrt T • gaussianPaperResidual lag T ω
  let U (p : Fin 4 × Fin 4) := {ω | a < |A ω p.1 p.2|}
  have hsub : {ω | 4*a < Real.sqrt T * ‖gaussianPaperResidual lag T ω‖} ⊆ ⋃ p, U p := by
    intro ω hω
    change 4*a < Real.sqrt T * ‖gaussianPaperResidual lag T ω‖ at hω
    have hn : 4*a < ‖A ω‖ := by
      simpa only [A, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hω
    simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq]
    by_contra! hall
    exact (not_lt_of_ge (frobenius_le_four_of_entry_le (A ω)
      (zero_le_one.trans ha) (fun i j => hall (i,j)))) hn
  calc
    _ ≤ ∑ p, gaussianSeedLaw.real (U p) :=
      (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le U)
    _ ≤ ∑ _p : Fin 4 × Fin 4, 1056/a := Finset.sum_le_sum fun p _ => by
      simpa only [U, A, Matrix.smul_apply, smul_eq_mul] using
        gaussianPaperResidual_entry_sqrtTail lag hT p.1 p.2 ha
    _ = _ := by simp; ring

theorem gaussianPaperResidual_boundedInProbability (lag : ℕ) :
    BoundedInProbability (fun _ => gaussianSeedLaw)
      (fun T ω => Real.sqrt T * ‖gaussianPaperResidual lag T ω‖) := by
  intro δ hδ
  let a := 1+16896/δ
  have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (by norm_num) hδ.le)
  have hap : 0 < a := zero_lt_one.trans_le ha
  refine ⟨4*a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (lag+2)] with T hT
  simp only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  refine (gaussianPaperResidual_sqrtTail lag hT ha).trans ((div_le_iff₀ hap).mpr ?_)
  dsimp only [a]
  rw [mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']
  linarith only [hδ]

theorem observationLagMoment_frobenius_rootT_of_proposition3
    (fit₁ fit₂ : (T : ℕ) → ObservedLoadingFit T)
    (R₁ R₂ : (T : ℕ) → ObservationPath T → M₂) (lag : ℕ)
    (hRate : UniformEntryBigO observationLaw
      (fun T ω => paperLagMomentByPairs (estimatedFactorVector fit₁ fit₂ T ω) T lag -
        paperLagMomentByPairs (rotatedTrueFactorVector R₁ R₂ T ω) T lag)
      (paperProposition3Rate lag))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (observationLaw T).real {ω | ε ≤ Real.sqrt T *
      ‖paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag -
        paperLagMoment (rotatedTrueFactorVector R₁ R₂ T ω) T lag‖}) atTop (𝓝 0) := by
  let X (T : ℕ) (ω : ObservationPath T) := Real.sqrt T •
    (paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag -
      paperLagMoment (rotatedTrueFactorVector R₁ R₂ T ω) T lag)
  have hX (a : ℝ) (ha : 0 < a) : Tendsto (fun T => (observationLaw T).real
      {ω | ∃ i j, a < |X T ω i j|}) atTop (𝓝 0) := by
    simpa only [X, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)] using
      observationLagMoment_rootT_of_proposition3 fit₁ fit₂ R₁ R₂ lag hRate a ha
  simpa only [X, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
    frobenius_tails_tendsto_of_entry_tails observationLaw X hX hε

/-- Error between the fitted coordinate times its curvature and the exact
sample residual scored in the population tangent direction. -/
def paperOffDiagonalRemainder (lag : Bool) (G Y C : M₄) (L R : M₂) : ℝ :=
  L 0 1 * paperOffDiagonalCurvature lag R -
    ((Y-Matrix.diagonal autoregression*G)*(C*Gᵀ)*(paperOffDiagonalTangent rightTransition)ᵀ).trace

private def paperOffDiagonalRemainderMultiplier (lag : Bool) (G C : M₄) (R : M₂) : ℝ :=
  let H := G*C*Gᵀ
  let D := paperOffDiagonalTangent R
  let D₀ := paperOffDiagonalTangent rightTransition
  let K := ‖G⁻¹‖*(1+Real.sqrt (32*‖C‖))
  ‖C*Gᵀ‖*‖D-D₀‖ + K*(‖paperPopulationWeight lag-H‖*‖D₀‖ + ‖H‖*‖D-D₀‖)

private theorem paperOffDiagonalRemainderMultiplier_tendsto {α : Type*} {l : Filter α}
    (lag : Bool) {G C : α → M₄} {R : α → M₂}
    (hG : Tendsto G l (𝓝 (gaussianGammaLag (if lag then 1 else 0))))
    (hC : Tendsto C l (𝓝 gaussianGammaZero⁻¹))
    (hR : Tendsto R l (𝓝 rightTransition)) :
    Tendsto (fun a => paperOffDiagonalRemainderMultiplier lag (G a) (C a) (R a)) l (𝓝 0) := by
  let G₀ := gaussianGammaLag (if lag then 1 else 0)
  let C₀ := gaussianGammaZero⁻¹
  let D₀ := paperOffDiagonalTangent rightTransition
  have hGt : Tendsto (fun a => (G a)ᵀ) l (𝓝 G₀ᵀ) :=
    continuous_id.matrix_transpose.continuousAt.tendsto.comp hG
  have hCt := hC.mul hGt
  have hH := (hG.mul hC).mul hGt
  have hH' : Tendsto (fun a => ‖paperPopulationWeight lag-G a*C a*(G a)ᵀ‖) l (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := paperPopulationWeight lag)).sub hH).norm
    simpa only [paperPopulationWeight, G₀, C₀, sub_self, norm_zero] using h
  have hc : Continuous paperOffDiagonalTangent := by
    apply continuous_matrix
    intro i j
    exact (continuous_id.matrix_elem (colIndex i) (colIndex j)).mul continuous_const
  have hD : Tendsto (fun a => ‖paperOffDiagonalTangent (R a)-D₀‖) l (𝓝 0) := by
    simpa only [Function.comp_apply, D₀, sub_self, norm_zero] using
      ((hc.continuousAt.tendsto.comp hR).sub (tendsto_const_nhds (x := D₀))).norm
  have hInv : ContinuousAt (Inv.inv : M₄ → M₄) G₀ := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using
      continuousAt_inv₀ (isUnit_iff_ne_zero.mp (gaussianGammaLag_isUnit_det (if lag then 1 else 0)))
  have hK := ((hInv.tendsto.comp hG).norm).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((hC.norm.const_mul 32).sqrt))
  have h := (hCt.norm.mul hD).add
    (hK.mul ((hH'.mul (tendsto_const_nhds (x := ‖D₀‖))).add (hH.norm.mul hD)))
  simpa only [Function.comp_apply, paperOffDiagonalRemainderMultiplier, D₀, zero_mul, mul_zero,
    add_zero] using h

private theorem paperOffDiagonalRemainder_local (lag : Bool) {ε : ℝ} (hε : 0 < ε) :
    let G₀ := gaussianGammaLag (if lag then 1 else 0)
    ∃ η > (0 : ℝ), ∀ (G Y C : M₄) (L R : M₂),
      dist (G,Y,C) (G₀,Matrix.diagonal autoregression*G₀,gaussianGammaZero⁻¹) < η →
      Cᵀ = C → normalizedProjectionMinimizer G Y C L R → 0 ≤ L 0 0 →
      |paperOffDiagonalRemainder lag G Y C L R| ≤ ‖Y-Matrix.diagonal autoregression*G‖ * ε ∧
        dist R rightTransition < ε := by
  intro G₀
  let target : Moments := (G₀,Matrix.diagonal autoregression*G₀,gaussianGammaZero⁻¹)
  let valid : Set Fit := {p | p.1.2.2ᵀ = p.1.2.2 ∧
    normalizedProjectionMinimizer p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 ∧ 0 ≤ p.2.1 0 0}
  let l := Filter.comap (Prod.fst : Fit → Moments) (𝓝 target) ⊓ 𝓟 valid
  let G (a : Fit) := a.1.1
  let Y (a : Fit) := a.1.2.1
  let C (a : Fit) := a.1.2.2
  let L (a : Fit) := a.2.1
  let R (a : Fit) := a.2.2
  have hm : Tendsto (Prod.fst : Fit → Moments) l (𝓝 target) := tendsto_comap.mono_left inf_le_left
  have hv : ∀ᶠ p in l, p ∈ valid :=
    (show ∀ᶠ p in 𝓟 valid, p ∈ valid from mem_principal_self _).filter_mono inf_le_right
  have hsnd : Continuous (Prod.snd : Moments → M₄ × M₄) := continuous_snd
  have hG : Tendsto G l (𝓝 G₀) :=
    (continuous_fst : Continuous (Prod.fst : Moments → M₄)).continuousAt.tendsto.comp hm
  have hY : Tendsto Y l (𝓝 (Matrix.diagonal autoregression*G₀)) :=
    (continuous_fst.comp hsnd).continuousAt.tendsto.comp hm
  have hC : Tendsto C l (𝓝 gaussianGammaZero⁻¹) :=
    (continuous_snd.comp hsnd).continuousAt.tendsto.comp hm
  have hG₀ := gaussianGammaLag_isUnit_det (if lag then 1 else 0)
  have hR := (normalizedProjectionMinimizer_parameters_tendsto hG₀ hG hY hC
    (hv.mono fun _ hp => hp.2.1) (hv.mono fun _ hp => hp.2.2)).2
  have hSmall := (paperOffDiagonalRemainderMultiplier_tendsto lag hG hC hR).eventually_le_const hε
  have hUnit : ∀ᶠ p in l, IsUnit (G p).det := by
    apply ((continuous_id.matrix_det.continuousAt.tendsto.comp hG).eventually_ne
      (isUnit_iff_ne_zero.mp hG₀)).mono
    exact fun _ hp => isUnit_iff_ne_zero.mpr hp
  have hClose : ∀ᶠ p in l, ‖C p-gaussianGammaZero⁻¹‖ ≤ (1/32 : ℝ) := by
    have hc := ((hC.sub (tendsto_const_nhds (x := gaussianGammaZero⁻¹))).norm)
    rw [sub_self, norm_zero] at hc
    exact hc.eventually_le_const (by norm_num)
  have hBound : ∀ᶠ p in l, |paperOffDiagonalRemainder lag (G p) (Y p) (C p) (L p) (R p)| ≤
      ‖Y p-Matrix.diagonal autoregression*G p‖*ε := by
    filter_upwards [hSmall,hUnit,hClose,hv] with p hs hu hc hp
    have hb := normalizedProjectionMinimizer_offDiagonal_relative_remainder lag
      (G p) (Y p) (C p) (L p) (R p) hu hc hp.1 hp.2.1
    exact hb.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have hRight := Metric.tendsto_nhds.mp hR ε hε
  obtain ⟨u,hu,v,hv,he⟩ := Filter.mem_inf_iff.mp (hBound.and hRight)
  obtain ⟨s,hs,hus⟩ := Filter.mem_comap.mp hu
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨η,hη,?_⟩
  intro G' Y' C' L' R' hnear hsym hmin hsign
  let p : Fit := ((G',Y',C'),(L',R'))
  have hp : p ∈ u ∩ v := ⟨hus (hball hnear), Filter.mem_principal.mp hv ⟨hsym,hmin,hsign⟩⟩
  rw [← he] at hp
  exact hp

/-- The finite-sample remainder of any sign-normalized global minimizer
vanishes at the root-sample-size scale. The assumptions are on the joint
sample moments and the frequency with which the fit satisfies the criterion. -/
theorem normalizedProjectionMinimizer_offDiagonal_rootT_remainder
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (P : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)]
    (lag : Bool) (G Y C : ∀ T, Ω T → M₄) (L R : ∀ T, Ω T → M₂)
    (hData : ∀ η > (0 : ℝ), let G₀ := gaussianGammaLag (if lag then 1 else 0)
      Tendsto (fun T => (P T).real {ω | η ≤
        dist (G T ω,Y T ω,C T ω) (G₀,Matrix.diagonal autoregression*G₀,gaussianGammaZero⁻¹)})
        atTop (𝓝 0))
    (hMin : Tendsto (fun T => (P T).real {ω | ¬ ((C T ω)ᵀ = C T ω ∧
      normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0)})
      atTop (𝓝 0))
    (hResidual : BoundedInProbability P (fun T ω => Real.sqrt T *
      ‖Y T ω-Matrix.diagonal autoregression*G T ω‖))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (P T).real {ω | ε ≤
      |Real.sqrt T * paperOffDiagonalRemainder lag (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω)|})
      atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  have hδ' : 0 < δ/3 := by linarith
  obtain ⟨M,hM,hTail⟩ := hResidual (δ/3) hδ'
  have he : 0 < ε/(2*M) := by positivity
  obtain ⟨η,hη,hlocal⟩ := paperOffDiagonalRemainder_local lag he
  filter_upwards [hTail, (hData η hη).eventually_lt_const hδ', hMin.eventually_lt_const hδ'] with T ht hd hm
  let G₀ := gaussianGammaLag (if lag then 1 else 0)
  let A := {ω | M < |Real.sqrt T * ‖Y T ω-Matrix.diagonal autoregression*G T ω‖|}
  let B := {ω | η ≤ dist (G T ω,Y T ω,C T ω)
    (G₀,Matrix.diagonal autoregression*G₀,gaussianGammaZero⁻¹)}
  let D := {ω | ¬ ((C T ω)ᵀ = C T ω ∧
    normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0)}
  have hsub : {ω | ε ≤ |Real.sqrt T *
      paperOffDiagonalRemainder lag (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω)|} ⊆ A ∪ (B ∪ D) := by
    intro ω hω
    change ε ≤ |Real.sqrt T *
      paperOffDiagonalRemainder lag (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω)| at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, A, B, D]
    by_contra! hn
    have hh := (hlocal _ _ _ _ _ hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2).1
    have hq := Real.sqrt_nonneg (T : ℝ)
    have hfit : Real.sqrt T * ‖Y T ω-Matrix.diagonal autoregression*G T ω‖ ≤ M :=
      (le_abs_self _).trans hn.1
    rw [abs_mul, abs_of_nonneg hq] at hω
    have hweak := (hω.trans (mul_le_mul_of_nonneg_left hh hq)).trans
      (show Real.sqrt T * (‖Y T ω-Matrix.diagonal autoregression*G T ω‖*(ε/(2*M))) ≤
          M*(ε/(2*M)) by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfit he.le)
    have hhalf : M*(ε/(2*M)) = ε/2 := by field_simp [hM.ne']
    linarith only [hweak,hhalf,hε]
  have hu := (measureReal_mono (μ := P T) hsub).trans ((measureReal_union_le A (B ∪ D)).trans
    (add_le_add le_rfl (measureReal_union_le B D)))
  change (P T).real A ≤ δ/3 at ht
  change (P T).real B < δ/3 at hd
  change (P T).real D < δ/3 at hm
  exact hu.trans_lt (by linarith only [ht,hd,hm])

theorem gaussianPaperLagMoment_frobenius_tendsto (lag : ℕ) :
    TendstoInMeasure gaussianSeedLaw (gaussianPaperLagMoment lag) atTop (fun _ => gaussianGammaLag lag) := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  have hentry (p : Fin 4 × Fin 4) (a : ℝ) (ha : 0 < a) :
      Tendsto (fun T => gaussianSeedLaw.real {ω | a ≤
        |gaussianPaperLagMoment lag T ω p.1 p.2 - gaussianGammaLag lag p.1 p.2|}) atTop (𝓝 0) := by
    simpa only [Real.dist_eq] using tendstoInMeasure_iff_measureReal_dist.mp
      (gaussianPaperLagMoment_entry_tendsto lag p.1 p.2) a ha
  have hX (a : ℝ) (ha : 0 < a) :
      Tendsto (fun T => gaussianSeedLaw.real {ω | ∃ i j,
        a < |(gaussianPaperLagMoment lag T ω-gaussianGammaLag lag) i j|}) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ (fun p : Fin 4 × Fin 4 => fun _ => hentry p a ha)
    simp only [Finset.sum_const_zero] at hs
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun T => ?_) hs
    let U (p : Fin 4 × Fin 4) := {ω | a ≤
      |gaussianPaperLagMoment lag T ω p.1 p.2 - gaussianGammaLag lag p.1 p.2|}
    refine (measureReal_mono (μ := gaussianSeedLaw) (s₂ := ⋃ p, U p) ?_).trans
      (measureReal_iUnion_fintype_le U)
    rintro ω ⟨i,j,h⟩
    exact Set.mem_iUnion.mpr ⟨(i,j),h.le⟩
  simpa only [dist_eq_norm_sub] using
    frobenius_tails_tendsto_of_entry_tails (fun _ => gaussianSeedLaw)
      (fun T ω => gaussianPaperLagMoment lag T ω-gaussianGammaLag lag) hX hε

private theorem gaussianPaperMetric_tendsto :
    TendstoInMeasure gaussianSeedLaw (fun T ω => (gaussianPaperLagMoment 0 T ω)⁻¹) atTop
      (fun _ => gaussianGammaZero⁻¹) := by
  have h := gaussianPaperLagMoment_frobenius_tendsto 0
  rw [gaussianGammaLag_zero] at h
  apply tendstoInMeasure_map_at_const h
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using
    continuousAt_inv₀ (isUnit_iff_ne_zero.mp gaussianGammaZero_isUnit_det)

/-- A selection of the paper's global minimum with its common sign fixed
on the high-probability region where the sample objective is well behaved. -/
def GaussianPaperNormalizedFit (lag : Bool) (L R : ℕ → GaussianSeedPath → M₂) : Prop :=
  ∀ T ω, let G := gaussianPaperLagMoment (if lag then 1 else 0) T ω
    let Y := gaussianPaperLagMoment ((if lag then 1 else 0)+1) T ω
    let C := (gaussianPaperLagMoment 0 T ω)⁻¹
    IsUnit G.det → ‖C-gaussianGammaZero⁻¹‖ ≤ (1/32 : ℝ) →
      normalizedProjectionMinimizer G Y C (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0

set_option maxHeartbeats 650000 in
private theorem gaussianPaperMinimizer_consistency_inputs
    (lag : Bool) (L R : ℕ → GaussianSeedPath → M₂) (hFit : GaussianPaperNormalizedFit lag L R) :
    let k : ℕ := if lag then 1 else 0
    let G := gaussianPaperLagMoment k
    let Y := gaussianPaperLagMoment (k+1)
    let C (T : ℕ) (ω : GaussianSeedPath) := (gaussianPaperLagMoment 0 T ω)⁻¹
    TendstoInMeasure gaussianSeedLaw (fun T ω => (G T ω,Y T ω,C T ω)) atTop
      (fun _ => (gaussianGammaLag k,Matrix.diagonal autoregression*gaussianGammaLag k,
        gaussianGammaZero⁻¹)) ∧
    Tendsto (fun T => gaussianSeedLaw.real {ω | ¬ ((C T ω)ᵀ = C T ω ∧
      normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0)})
      atTop (𝓝 0) := by
  intro k G Y C
  have hYC : TendstoInMeasure gaussianSeedLaw (fun T ω => (Y T ω,C T ω)) atTop
      (fun _ => (gaussianGammaLag (k+1),gaussianGammaZero⁻¹)) :=
    tendstoInMeasure_pair_at_const (E := M₄) (F := M₄) (X := Y) (Y := C)
      (x := gaussianGammaLag (k+1)) (y := gaussianGammaZero⁻¹)
      (gaussianPaperLagMoment_frobenius_tendsto (k+1)) gaussianPaperMetric_tendsto
  have hData : TendstoInMeasure gaussianSeedLaw (fun T ω => (G T ω,Y T ω,C T ω)) atTop
      (fun _ => (gaussianGammaLag k,gaussianGammaLag (k+1),gaussianGammaZero⁻¹)) :=
    tendstoInMeasure_pair_at_const (E := M₄) (F := M₄ × M₄) (X := G)
      (Y := fun T ω => (Y T ω,C T ω)) (x := gaussianGammaLag k)
      (y := (gaussianGammaLag (k+1),gaussianGammaZero⁻¹))
      (gaussianPaperLagMoment_frobenius_tendsto k) hYC
  rw [gaussianGammaLag_succ k] at hData
  have hC := tendstoInMeasure_iff_measureReal_dist.mp gaussianPaperMetric_tendsto (1/32) (by norm_num)
  have hG := gaussianPaperLagMoment_singular_prob_tendsto k
  have hs (T : ℕ) (ω : GaussianSeedPath) : (C T ω)ᵀ = C T ω := by
    simp [C, Matrix.transpose_nonsing_inv, gaussianPaperLagMoment, paperLagMoment,
      Matrix.transpose_sum, Matrix.transpose_vecMulVec]
  have hMin : Tendsto (fun T => gaussianSeedLaw.real
      {ω | ¬ ((C T ω)ᵀ = C T ω ∧
        normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0)})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun T => ?_) (by simpa only [add_zero] using hG.add hC)
    have hsub : {ω | ¬ ((C T ω)ᵀ = C T ω ∧
        normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0)} ⊆
        {ω | ¬ IsUnit (G T ω).det} ∪ {ω | (1/32 : ℝ) ≤ dist (C T ω) gaussianGammaZero⁻¹} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, dist_eq_norm_sub]
      by_contra! hn
      exact hω ⟨hs T ω,hFit T ω hn.1 hn.2.le⟩
    exact (measureReal_mono (μ := gaussianSeedLaw) hsub).trans (measureReal_union_le _ _)
  exact ⟨hData,hMin⟩

/-- Any sign-normalized global fit of the original sample objectives to the
true factors has a negligible estimating-equation remainder. -/
theorem gaussianPaperMinimizer_rootT_remainder
    (lag : Bool) (L R : ℕ → GaussianSeedPath → M₂) (hFit : GaussianPaperNormalizedFit lag L R) :
    let k : ℕ := if lag then 1 else 0
    TendstoInMeasure gaussianSeedLaw
      (fun (T : ℕ) ω => Real.sqrt T * paperOffDiagonalRemainder lag
        (gaussianPaperLagMoment k T ω) (gaussianPaperLagMoment (k+1) T ω)
        (gaussianPaperLagMoment 0 T ω)⁻¹ (L T ω) (R T ω)) atTop (fun _ => 0) := by
  intro k
  obtain ⟨hData,hMin⟩ := gaussianPaperMinimizer_consistency_inputs lag L R hFit
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  simpa only [Real.dist_eq, sub_zero] using
    normalizedProjectionMinimizer_offDiagonal_rootT_remainder (fun _ => gaussianSeedLaw) lag
      (gaussianPaperLagMoment k) (gaussianPaperLagMoment (k+1)) (fun T ω => (gaussianPaperLagMoment 0 T ω)⁻¹)
      L R (tendstoInMeasure_iff_measureReal_dist.mp hData)
      hMin (gaussianPaperResidual_boundedInProbability k) hε

/-- Right coefficient consistency over arbitrary sample-size-dependent
probability spaces, including the observed factor model. -/
theorem normalizedProjectionMinimizer_right_tail_tendsto
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (P : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)]
    (lag : Bool) (G Y C : ∀ T, Ω T → M₄) (L R : ∀ T, Ω T → M₂)
    (hData : ∀ η > (0 : ℝ), let G₀ := gaussianGammaLag (if lag then 1 else 0)
      Tendsto (fun T => (P T).real {ω | η ≤
        dist (G T ω,Y T ω,C T ω) (G₀,Matrix.diagonal autoregression*G₀,gaussianGammaZero⁻¹)})
        atTop (𝓝 0))
    (hMin : Tendsto (fun T => (P T).real {ω | ¬ ((C T ω)ᵀ = C T ω ∧
      normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0)})
      atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun T => (P T).real {ω | ε ≤ dist (R T ω) rightTransition})
      atTop (𝓝 0) := by
  let k : ℕ := if lag then 1 else 0
  intro ε hε
  obtain ⟨η,hη,hlocal⟩ := paperOffDiagonalRemainder_local lag hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => ?_) (by simpa only [add_zero] using (hData η hη).add hMin)
  let A := {ω | η ≤ dist (G T ω,Y T ω,C T ω)
    (gaussianGammaLag k,Matrix.diagonal autoregression*gaussianGammaLag k,gaussianGammaZero⁻¹)}
  let B := {ω | ¬ ((C T ω)ᵀ = C T ω ∧
    normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (L T ω) (R T ω) ∧ 0 ≤ L T ω 0 0)}
  have hsub : {ω | ε ≤ dist (R T ω) rightTransition} ⊆ A ∪ B := by
    intro ω hω
    simp only [A,B,Set.mem_union,Set.mem_ofPred_eq]
    by_contra! ho
    exact (not_lt_of_ge hω) ((hlocal _ _ _ _ _ ho.1 ho.2.1 ho.2.2.1 ho.2.2.2).2)
  exact (measureReal_mono (μ := P T) hsub).trans (measureReal_union_le A B)

/-- The right coefficient, including the terms used in the fitted curvature,
is consistent for every global selection with the sign fixed. -/
theorem gaussianPaperMinimizer_right_tendsto (lag : Bool) (L R : ℕ → GaussianSeedPath → M₂)
    (hFit : GaussianPaperNormalizedFit lag L R) :
    TendstoInMeasure gaussianSeedLaw R atTop (fun _ => rightTransition) := by
  let k : ℕ := if lag then 1 else 0
  obtain ⟨hData,hMin⟩ := gaussianPaperMinimizer_consistency_inputs lag L R hFit
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  exact normalizedProjectionMinimizer_right_tail_tendsto (fun _ => gaussianSeedLaw) lag
    (gaussianPaperLagMoment k) (gaussianPaperLagMoment (k+1)) (fun T ω => (gaussianPaperLagMoment 0 T ω)⁻¹)
    L R (tendstoInMeasure_iff_measureReal_dist.mp hData) hMin

end

end PoetFormal.DynamicMatrixFactor
