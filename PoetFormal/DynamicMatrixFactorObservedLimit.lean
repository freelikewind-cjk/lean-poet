import PoetFormal.DynamicMatrixFactorObservedEstimator

/-! Inference for the actual observed global argmins on their
sample-size-dependent probability spaces. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

private theorem boundedLipschitz_integral_diff_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    {M : ℝ} (hM : ∀ x y, dist (f x) (f y) ≤ M)
    {η : ℝ} (hη : 0 ≤ η) :
    |(∫ x, f x ∂P.map Y) - (∫ x, f x ∂P.map X)| ≤
      (K : ℝ)*η + M*P.real {ω | η ≤ dist (Y ω) (X ω)} := by
  have hf_cont : Continuous f := hf.continuous
  have hint (Z : Ω → E) (hZ : AEMeasurable Z P) :
      Integrable (fun ω => f (Z ω)) P := by
    refine Integrable.of_bound (hf_cont.measurable.comp_aemeasurable hZ).aestronglyMeasurable
      (‖f 0‖+M) (ae_of_all _ fun ω => ?_)
    have h := (abs_sub_abs_le_abs_sub (f (Z ω)) (f 0)).trans (hM (Z ω) 0)
    simpa only [Real.norm_eq_abs] using sub_le_iff_le_add'.mp h
  have hDiff : Integrable (fun ω => ‖f (Y ω)-f (X ω)‖) P :=
    ((hint Y hY).sub (hint X hX)).norm
  let A := {ω | dist (Y ω) (X ω) < η}
  let B := {ω | η ≤ dist (Y ω) (X ω)}
  have hA : NullMeasurableSet A P :=
    nullMeasurableSet_lt (by fun_prop) aemeasurable_const
  have hcomp : Aᶜ = B := by ext ω; simp [A,B,not_lt]
  rw [integral_map hY (by fun_prop), integral_map hX (by fun_prop),
    ← integral_sub (hint Y hY) (hint X hX), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, ‖f (Y ω)-f (X ω)‖ ∂P := norm_integral_le_integral_norm _
    _ = (∫ ω in A, ‖f (Y ω)-f (X ω)‖ ∂P) + (∫ ω in B, ‖f (Y ω)-f (X ω)‖ ∂P) := by
      rw [← hcomp, integral_add_compl₀ hA hDiff]
    _ ≤ (∫ _ in A, (K : ℝ)*η ∂P) + (∫ _ in B, M ∂P) := by
      refine add_le_add (setIntegral_mono_on₀ hDiff.integrableOn integrableOn_const hA ?_)
        (setIntegral_mono hDiff.integrableOn integrableOn_const ?_)
      · intro ω hw
        change dist (Y ω) (X ω) < η at hw
        change ‖f (Y ω)-f (X ω)‖ ≤ (K : ℝ)*η
        exact hf.norm_sub_le_of_le (by simpa only [dist_eq_norm] using hw.le)
      · intro ω
        change ‖f (Y ω)-f (X ω)‖ ≤ M
        rw [← dist_eq_norm]
        exact hM _ _
    _ ≤ _ := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul, B]
      have h := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := P) (s := A))
        (mul_nonneg K.coe_nonneg hη)
      nlinarith only [h]

/-- Convergence in distribution is unchanged by a perturbation vanishing
in probability even when the sample space and measure vary with sample size. -/
theorem tendstoInDistribution_of_distance_tails
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' E : Type*} [MeasurableSpace Ω'] [MeasurableSpace E] [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [BorelSpace E]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X Y : ∀ n, Ω n → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z P Q)
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hClose : ∀ ε > (0 : ℝ),
      Tendsto (fun n => (P n).real {ω | ε ≤ dist (Y n ω) (X n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z P Q := by
  refine ⟨hY,hX.aemeasurable_limit,tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f ⟨M,hM⟩ ⟨K,hK⟩
  have hBase := tendsto_iff_forall_lipschitz_integral_tendsto.mp hX.tendsto f ⟨M,hM⟩ ⟨K,hK⟩
  let a (n : ℕ) := ∫ x, f x ∂(P n).map (X n)
  let b (n : ℕ) := ∫ x, f x ∂(P n).map (Y n)
  have hDiff : Tendsto (fun n => b n-a n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(2*((K : ℝ)+1))
    have hη : 0 < η := by dsimp only [η]; positivity
    have hc : (K : ℝ)*η ≤ ε/2 := by
      have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (show 0 ≤ (1 : ℝ) by norm_num) : (K : ℝ) ≤ (K : ℝ)+1) hη.le
      have he : ((K : ℝ)+1)*η = ε/2 := by
        dsimp only [η]
        field_simp
      rwa [he] at h
    have hTail := (hClose η hη).const_mul M
    rw [mul_zero] at hTail
    filter_upwards [hTail.eventually_lt_const (show (0 : ℝ) < ε/2 by positivity)] with n hn
    have hb := boundedLipschitz_integral_diff_le (P n) (hX.forall_aemeasurable n) (hY n) hK hM hη.le
    change |b n-a n| ≤ (K : ℝ)*η + M*(P n).real {ω | η ≤ dist (Y n ω) (X n ω)} at hb
    rw [Real.dist_eq,sub_zero]
    linarith only [hc,hb,hn]
  change Tendsto b atTop (𝓝 (∫ x, f x ∂Q.map Z))
  have ha : Tendsto a atTop (𝓝 (∫ x, f x ∂Q.map Z)) := hBase
  simpa only [add_zero,add_sub_cancel] using ha.add hDiff

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private abbrev LoadingFits := (T : ℕ) → ObservedLoadingFit T
private abbrev Rotations := (T : ℕ) → ObservationPath T → M₂

theorem alignObservedCoefficientPair_measurable {Ω : Type*} [MeasurableSpace Ω]
    {R₁ R₂ L R : Ω → M₂} (h₁ : Measurable R₁) (h₂ : Measurable R₂)
    (hL : Measurable L) (hR : Measurable R) :
    Measurable (fun ω => alignObservedCoefficientPair (R₁ ω) (R₂ ω) (L ω) (R ω)) := by
  let A (ω : Ω) := (R₁ ω)ᵀ*L ω*R₁ ω
  let B (ω : Ω) := (R₂ ω)ᵀ*R ω*R₂ ω
  have ha : Measurable A :=
    matrix_mul_measurable _ _ (matrix_mul_measurable _ _ (matrix_transpose_measurable _ h₁) hL) h₁
  have hb : Measurable B :=
    matrix_mul_measurable _ _ (matrix_mul_measurable _ _ (matrix_transpose_measurable _ h₂) hR) h₂
  have hn {X : Ω → M₂} (hX : Measurable X) : Measurable (fun ω => -X ω) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [Matrix.neg_apply]
    exact measurable_neg.comp (hX.eval_matrix (i := i) (j := j))
  have hs : MeasurableSet {ω | 0 ≤ A ω 0 0} :=
    measurableSet_le measurable_const (ha.eval_matrix (i := 0) (j := 0))
  exact Measurable.ite hs (ha.prodMk hb) ((hn ha).prodMk (hn hb))

theorem alignObservedCoefficientPair_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R₁ R₂ L R : Ω → M₂} (h₁ : AEMeasurable R₁ P) (h₂ : AEMeasurable R₂ P)
    (hL : AEMeasurable L P) (hR : AEMeasurable R P) :
    AEMeasurable (fun ω => alignObservedCoefficientPair (R₁ ω) (R₂ ω) (L ω) (R ω)) P := by
  refine (alignObservedCoefficientPair_measurable h₁.measurable_mk h₂.measurable_mk
    hL.measurable_mk hR.measurable_mk).aemeasurable.congr ?_
  filter_upwards [h₁.ae_eq_mk,h₂.ae_eq_mk,hL.ae_eq_mk,hR.ae_eq_mk] with ω hr₁ hr₂ hl hr
  rw [← hr₁,← hr₂,← hl,← hr]

private theorem paperOffDiagonalCurvature_continuous (lag : Bool) :
    Continuous (paperOffDiagonalCurvature lag) := by
  have h₀ := (continuous_id : Continuous (id : M₂ → M₂)).matrix_elem 0 0
  have h₁ := (continuous_id : Continuous (id : M₂ → M₂)).matrix_elem 1 1
  cases lag
  · exact h₀.add (h₁.const_mul (4 : ℝ))
  · exact (h₀.const_mul (16/25 : ℝ)).add (h₁.const_mul (4/25 : ℝ))

private theorem paperOffDiagonalCurvature_measurable (lag : Bool) :
    Measurable (paperOffDiagonalCurvature lag) := by
  have h₀ := Matrix.measurable_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) (α := ℝ)
  have h₁ := Matrix.measurable_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) (α := ℝ)
  cases lag
  · exact h₀.add (h₁.const_mul (4 : ℝ))
  · exact (h₀.const_mul (16/25 : ℝ)).add (h₁.const_mul (4/25 : ℝ))

theorem observationAlignedGlobalFit_curvature_tendsto
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : Bool) (L R : Rotations)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k)
    (hFit : ObservationPaperGlobalFit fit₁ fit₂ lag L R) :
    ObservationConvergesInProbability (fun T ω => paperOffDiagonalCurvature lag
      (alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)).2)
      (paperOffDiagonalCurvature lag rightTransition) :=
  ObservationConvergesInProbability.map_at_const
    (E := M₂) (F := ℝ) (g := paperOffDiagonalCurvature lag) (x := rightTransition)
    (observationAlignedGlobalFit_right_tendsto fit₁ fit₂ R₁ R₂ lag L R h₁ h₂ hRate hFit)
    (paperOffDiagonalCurvature_continuous lag).continuousAt

set_option maxHeartbeats 1000000 in
/-- For the paper's actual Gaussian observation model and exact two sample
objectives, the aligned fitted coordinate has the asserted limit, conditional
on the first-stage lag-moment bounds of Proposition 3. -/
theorem observationAlignedGlobalFit_offDiagonal_tendsto
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : Bool) (L R : Rotations)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k)
    (hFit : ObservationPaperGlobalFit fit₁ fit₂ lag L R)
    (hMeas : ∀ T, AEMeasurable (fun ω => alignObservedCoefficientPair
      (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)) (observationLaw T)) :
    TendstoInDistribution (fun (T : ℕ) ω => Real.sqrt T *
      (alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)).1 0 1)
      atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (if lag then 650/289 else 11/4)) := by
  let P (T : ℕ) (ω : ObservationPath T) :=
    alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)
  let c₀ := paperOffDiagonalCurvature lag rightTransition
  let c (T : ℕ) (ω : ObservationPath T) := paperOffDiagonalCurvature lag (P T ω).2
  let Y (T : ℕ) (ω : ObservationPath T) := Real.sqrt T * (P T ω).1 0 1
  let X (T : ℕ) (ω : ObservationPath T) := Y T ω*c T ω
  let S (T : ℕ) (ω : ObservationPath T) := gaussianPaperPopulationScore lag T ω.1
  let ν := gaussianReal 0 (if lag then 26/25 else 11)
  have hpos : 0 < c₀ := by cases lag <;> norm_num [c₀,paperOffDiagonalCurvature_true]
  have hY (T : ℕ) : AEMeasurable (Y T) (observationLaw T) :=
    ((Matrix.measurable_apply (i := (0 : Fin 2)) (j := (1 : Fin 2))).comp_aemeasurable
      (measurable_fst.comp_aemeasurable (hMeas T))).const_mul _
  have hc (T : ℕ) : AEMeasurable (c T) (observationLaw T) :=
    (paperOffDiagonalCurvature_measurable lag).comp_aemeasurable
      (measurable_snd.comp_aemeasurable (hMeas T))
  have hXm (T : ℕ) : AEMeasurable (X T) (observationLaw T) := (hY T).mul (hc T)
  have hC : ObservationConvergesInProbability c c₀ :=
    observationAlignedGlobalFit_curvature_tendsto fit₁ fit₂ R₁ R₂ lag L R h₁ h₂ hRate hFit
  have hX : TendstoInDistribution X atTop (id : ℝ → ℝ) observationLaw ν := by
    apply tendstoInDistribution_of_distance_tails (X := S) (Y := X)
      (latentPopulationScore_observation_tendsto lag) hXm
    intro ε hε
    have h := observationAlignedGlobalFit_score_error fit₁ fit₂ R₁ R₂ lag L R h₁ h₂ hRate hFit ε hε
    simpa only [Real.dist_eq,sub_zero,X,Y,c,P,S] using h
  have hPair₀ : TendstoInDistribution (fun T ω => (X T ω,c₀)) atTop
      (fun x : ℝ => (x,c₀)) observationLaw ν :=
    hX.continuous_comp (g := fun x => (x,c₀)) (continuous_id.prodMk continuous_const)
  have hPair : TendstoInDistribution (fun T ω => (X T ω,c T ω)) atTop
      (fun x : ℝ => (x,c₀)) observationLaw ν := by
    apply tendstoInDistribution_of_distance_tails (X := fun T ω => (X T ω,c₀)) hPair₀
      (fun T => (hXm T).prodMk (hc T))
    intro ε hε
    have he (T : ℕ) (ω : ObservationPath T) :
        dist (X T ω,c T ω) (X T ω,c₀) = dist (c T ω) c₀ := by
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    simpa only [he] using hC ε hε
  let F (T : ℕ) (ω : ObservationPath T) := X T ω / max (c₀/2) (c T ω)
  have hf : Continuous (fun z : ℝ × ℝ => z.1 / max (c₀/2) z.2) :=
    continuous_fst.div (continuous_const.max continuous_snd)
      (fun z => ne_of_gt (lt_of_lt_of_le (by positivity : 0 < c₀/2) (le_max_left _ _)))
  have hmax : max (c₀/2) c₀ = c₀ := max_eq_right (by linarith)
  have hF : TendstoInDistribution F atTop (fun x : ℝ => x/c₀) observationLaw ν := by
    simpa only [F,Function.comp_def,hmax] using hPair.continuous_comp hf
  have hD : ∀ ε > (0 : ℝ), Tendsto (fun T => (observationLaw T).real
      {ω | ε ≤ dist (Y T ω) (F T ω)}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun T => measureReal_mono (μ := observationLaw T) ?_)
      (hC (c₀/2) (by positivity))
    intro ω hω
    by_cases h : c₀/2 ≤ c T ω
    · have hne : c T ω ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < c₀/2) h)
      have he : F T ω = Y T ω := by
        dsimp only [F,X]
        rw [max_eq_right h,mul_div_cancel_right₀ _ hne]
      change ε ≤ dist (Y T ω) (F T ω) at hω
      rw [he,dist_self] at hω
      exact (not_le_of_gt hε hω).elim
    · change c₀/2 ≤ dist (c T ω) c₀
      rw [Real.dist_eq,abs_of_nonpos (by linarith only [lt_of_not_ge h,hpos])]
      linarith only [lt_of_not_ge h]
  have h := tendstoInDistribution_of_distance_tails hF hY hD
  have hm : ν.map (fun x : ℝ => x/c₀) = gaussianReal 0 (if lag then 650/289 else 11/4) := by
    rw [show (fun x : ℝ => x/c₀) = fun x => c₀⁻¹*x by funext x; rw [div_eq_mul_inv,mul_comm]]
    dsimp only [ν]
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    cases lag <;> norm_num [c₀,paperOffDiagonalCurvature_true]
  refine ⟨hY,aemeasurable_id,?_⟩
  have he : (⟨ν.map (fun x : ℝ => x/c₀),inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (if lag then 650/289 else 11/4)).map id,inferInstance⟩ := by
    apply Subtype.ext
    simpa only [Measure.map_id] using hm
  exact he ▸ h.tendsto

/-- Both original estimators share the first-stage loads and the same
alignment. Their observed-coordinate variances violate the proposed order. -/
theorem observationAlignedGlobalFit_variance_reversal
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (L R : Bool → Rotations)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k)
    (hFit : ∀ lag, ObservationPaperGlobalFit fit₁ fit₂ lag (L lag) (R lag))
    (hMeas : ∀ lag T, AEMeasurable (fun ω => alignObservedCoefficientPair
      (R₁ T ω) (R₂ T ω) (L lag T ω) (R lag T ω)) (observationLaw T)) :
    let θ (lag : Bool) (T : ℕ) (ω : ObservationPath T) := Real.sqrt T *
      (alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L lag T ω) (R lag T ω)).1 0 1
    TendstoInDistribution (θ false) atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (11/4)) ∧
    TendstoInDistribution (θ true) atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (650/289)) ∧
    (650/289 : ℝ) - 11/4 = -579/1156 ∧ (650/289 : ℝ) < 11/4 := by
  intro θ
  refine ⟨?_,?_,by norm_num,by norm_num⟩
  · simpa only [θ,Bool.false_eq_true,ite_false] using
      observationAlignedGlobalFit_offDiagonal_tendsto fit₁ fit₂ R₁ R₂ false (L false) (R false)
        h₁ h₂ hRate (hFit false) (hMeas false)
  · simpa only [θ,ite_true] using
      observationAlignedGlobalFit_offDiagonal_tendsto fit₁ fit₂ R₁ R₂ true (L true) (R true)
        h₁ h₂ hRate (hFit true) (hMeas true)

end

end PoetFormal.DynamicMatrixFactor
