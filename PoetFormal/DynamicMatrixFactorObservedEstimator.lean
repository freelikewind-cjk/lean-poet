import PoetFormal.DynamicMatrixFactorEstimatorLimit

/-! Transition from the observed factor projections to the normalized
estimating equations in the coordinates of the Gaussian latent factors. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
private abbrev LoadingFits := (T : ℕ) → ObservedLoadingFit T
private abbrev Rotations := (T : ℕ) → ObservationPath T → M₂

theorem orthogonalConjugate_frobeniusNorm {k : ℕ} (Q A : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Qᵀ*Q = 1) : ‖Q*A*Qᵀ‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← matrixFrobenius_eq_norm, ← matrixFrobenius_eq_norm A, matrixFrobenius_sq,
    matrixFrobenius_sq]
  exact orthogonalConjugate_energy Q A hQ

theorem orthogonalConjugate_back {k : ℕ} (Q A : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Qᵀ*Q = 1) : Qᵀ*(Q*A*Qᵀ)*Q = A := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, Matrix.mul_one]

theorem orthogonalConjugate_det {k : ℕ} (Q A : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Qᵀ*Q = 1) : (Q*A*Qᵀ).det = A.det := by
  have h := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_one] at h
  simp only [Matrix.det_mul]
  calc
    _ = ((Qᵀ).det*Q.det)*A.det := by ring
    _ = _ := by rw [h,one_mul]

/-- Align the sample lag matrix computed from the observed factor estimates.
The full-sample rotations are the same at every time and every lag. -/
def observationAlignedLagMoment (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations)
    (lag T : ℕ) (ω : ObservationPath T) : M₄ :=
  let Q := transitionOfPair (R₁ T ω) (R₂ T ω)
  Qᵀ * paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag * Q

theorem observationAlignedLagMoment_det (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations)
    (lag T : ℕ) (ω : ObservationPath T)
    (h₁ : (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : (R₂ T ω)ᵀ*R₂ T ω = 1) :
    (observationAlignedLagMoment fit₁ fit₂ R₁ R₂ lag T ω).det =
      (paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag).det := by
  let Q := transitionOfPair (R₁ T ω) (R₂ T ω)
  have hQ := transitionOfPair_orthogonal _ _ h₁ h₂
  have hQT : (Qᵀ)ᵀ*Qᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using (mul_eq_one_comm.mp hQ)
  simpa only [observationAlignedLagMoment, Q, Matrix.transpose_transpose] using
    orthogonalConjugate_det Qᵀ (paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag) hQT

/-- The assumption here is exactly the entrywise Proposition 3 bound
before changing denominators. -/
def ObservationLagMomentRate (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : ℕ) : Prop :=
  UniformEntryBigO observationLaw
    (fun T ω => paperLagMomentByPairs (estimatedFactorVector fit₁ fit₂ T ω) T lag -
      paperLagMomentByPairs (rotatedTrueFactorVector R₁ R₂ T ω) T lag)
    (paperProposition3Rate lag)

theorem observationAlignedLagMoment_error_eq (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations)
    (lag T : ℕ) (ω : ObservationPath T)
    (h₁ : (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : (R₂ T ω)ᵀ*R₂ T ω = 1) :
    let Q := transitionOfPair (R₁ T ω) (R₂ T ω)
    observationAlignedLagMoment fit₁ fit₂ R₁ R₂ lag T ω - gaussianPaperLagMoment lag T ω.1 =
      Qᵀ * (paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag -
        paperLagMoment (rotatedTrueFactorVector R₁ R₂ T ω) T lag) * Q := by
  intro Q
  have hQ : Qᵀ*Q = 1 := transitionOfPair_orthogonal _ _ h₁ h₂
  have hRot : paperLagMoment (rotatedTrueFactorVector R₁ R₂ T ω) T lag =
      Q*gaussianPaperLagMoment lag T ω.1*Qᵀ :=
    paperLagMoment_rotated_factors _ _ _ _ _
  rw [hRot, Matrix.mul_sub, Matrix.sub_mul, orthogonalConjugate_back Q _ hQ]
  rfl

theorem observationAlignedLagMoment_rootT (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations)
    (lag : ℕ) (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1)
    (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ObservationLagMomentRate fit₁ fit₂ R₁ R₂ lag) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (observationLaw T).real {ω | ε ≤ Real.sqrt T *
      ‖observationAlignedLagMoment fit₁ fit₂ R₁ R₂ lag T ω - gaussianPaperLagMoment lag T ω.1‖})
      atTop (𝓝 0) := by
  have hn (T : ℕ) (ω : ObservationPath T) :
      ‖observationAlignedLagMoment fit₁ fit₂ R₁ R₂ lag T ω - gaussianPaperLagMoment lag T ω.1‖ =
        ‖paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag -
          paperLagMoment (rotatedTrueFactorVector R₁ R₂ T ω) T lag‖ := by
    let Q := transitionOfPair (R₁ T ω) (R₂ T ω)
    have hQ : Qᵀ*Q = 1 := transitionOfPair_orthogonal _ _ (h₁ T ω) (h₂ T ω)
    rw [observationAlignedLagMoment_error_eq _ _ _ _ _ _ _ (h₁ T ω) (h₂ T ω)]
    have h := orthogonalConjugate_frobeniusNorm Qᵀ
      (paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag -
        paperLagMoment (rotatedTrueFactorVector R₁ R₂ T ω) T lag)
      (by simpa only [Matrix.transpose_transpose] using (mul_eq_one_comm.mp hQ))
    simpa only [Matrix.transpose_transpose] using h
  simpa only [hn] using
    (observationLagMoment_frobenius_rootT_of_proposition3 fit₁ fit₂ R₁ R₂ lag hRate hε)

/-- Rotating the estimated coefficient pair back preserves a global
minimum. Fixing its common sign preserves the same fitted transition. -/
def alignObservedCoefficientPair (R₁ R₂ L R : M₂) : M₂ × M₂ :=
  let left := R₁ᵀ*L*R₁
  let right := R₂ᵀ*R*R₂
  if 0 ≤ left 0 0 then (left,right) else (-left,-right)

theorem alignObservedCoefficientPair_minimizes (R₁ R₂ L R : M₂) (G Y G₀ : M₄)
    (h₁ : R₁ᵀ*R₁ = 1) (h₂ : R₂ᵀ*R₂ = 1) (h₀ : IsUnit G₀.det)
    (hFit : normalizedProjectionMinimizer G Y G₀⁻¹ L R) :
    let Q := transitionOfPair R₁ R₂
    let p := alignObservedCoefficientPair R₁ R₂ L R
    normalizedProjectionMinimizer (Qᵀ*G*Q) (Qᵀ*Y*Q) (Qᵀ*G₀*Q)⁻¹ p.1 p.2 ∧
      0 ≤ p.1 0 0 := by
  intro Q p
  have h₁' : (R₁ᵀ)ᵀ*R₁ᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using (mul_eq_one_comm.mp h₁)
  have h₂' : (R₂ᵀ)ᵀ*R₂ᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using (mul_eq_one_comm.mp h₂)
  have hQ : transitionOfPair R₁ᵀ R₂ᵀ = Qᵀ := by ext i j; rfl
  have ha := (normalizedProjectionMinimizer_rotated_pair R₁ᵀ R₂ᵀ L R G Y G₀ h₁' h₂' h₀).2 hFit
  rw [hQ, Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose] at ha
  dsimp only [p, alignObservedCoefficientPair]
  by_cases hs : 0 ≤ (R₁ᵀ*L*R₁) 0 0
  · simpa only [hs, ite_true] using And.intro ha hs
  · simp only [hs, ite_false]
    exact ⟨normalizedProjectionMinimizer_neg ha, by
      simpa only [Matrix.neg_apply, neg_nonneg] using (le_of_lt (not_le.mp hs))⟩

theorem observationLaw_real_preimage_fst {T : ℕ} {A : Set GaussianSeedPath} (hA : MeasurableSet A) :
    (observationLaw T).real (Prod.fst ⁻¹' A) = gaussianSeedLaw.real A := by
  rw [← observationLaw_map_fst T, measureReal_def, measureReal_def, Measure.map_apply measurable_fst hA]

private theorem matrixFrobenius_norm_measurable {k : ℕ} :
    Measurable (norm : Matrix (Fin k) (Fin k) ℝ → ℝ) := by
  change Measurable (fun A : Matrix (Fin k) (Fin k) ℝ => ‖A‖)
  simp_rw [← matrixFrobenius_eq_norm]
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (Matrix.measurable_apply (i := i) (j := j)).pow_const 2).sqrt

private theorem gaussianPaperLagMoment_norm_sub_measurable (lag T : ℕ) (A : M₄) :
    Measurable (fun ω => ‖gaussianPaperLagMoment lag T ω-A‖) := by
  apply matrixFrobenius_norm_measurable.comp
  apply Matrix.measurable_iff.mpr
  intro i j
  simp only [Matrix.sub_apply]
  exact measurable_sub.comp ((gaussianPaperLagMoment_entry_measurable lag T i j).prodMk measurable_const)

theorem gaussianPaperResidual_measurable (lag T : ℕ) :
    Measurable (gaussianPaperResidual lag T) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  simp only [gaussianPaperResidual, Matrix.sub_apply, Matrix.diagonal_mul]
  exact measurable_sub.comp ((gaussianPaperLagMoment_entry_measurable (lag+1) T i j).prodMk
    ((gaussianPaperLagMoment_entry_measurable lag T i j).const_mul (autoregression i)))

private theorem latentLagMoment_observation_tail (lag : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (observationLaw T).real {ω | ε ≤
      ‖gaussianPaperLagMoment lag T ω.1 - gaussianGammaLag lag‖}) atTop (𝓝 0) := by
  have h := tendstoInMeasure_iff_measureReal_dist.mp (gaussianPaperLagMoment_frobenius_tendsto lag) ε hε
  simp only [dist_eq_norm_sub] at h
  refine h.congr fun T => ?_
  let A := {ω | ε ≤ ‖gaussianPaperLagMoment lag T ω-gaussianGammaLag lag‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const (gaussianPaperLagMoment_norm_sub_measurable _ _ _)
  exact (observationLaw_real_preimage_fst (T := T) (A := A) hA).symm

theorem latentResidual_observation_boundedInProbability (lag : ℕ) :
    BoundedInProbability observationLaw
      (fun T ω => Real.sqrt T * ‖gaussianPaperResidual lag T ω.1‖) := by
  intro δ hδ
  obtain ⟨M,hM,h⟩ := gaussianPaperResidual_boundedInProbability lag δ hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with T ht
  let A := {ω | M < |Real.sqrt T * ‖gaussianPaperResidual lag T ω‖|}
  have hMeas : Measurable (fun ω => |Real.sqrt T * ‖gaussianPaperResidual lag T ω‖|) :=
    continuous_abs.measurable.comp
      ((matrixFrobenius_norm_measurable.comp (gaussianPaperResidual_measurable lag T)).const_mul _)
  have hA : MeasurableSet A := measurableSet_lt measurable_const hMeas
  exact (observationLaw_real_preimage_fst (T := T) (A := A) hA).le.trans ht

theorem latentPopulationScore_observation_tendsto (lag : Bool) :
    TendstoInDistribution
      (fun T (ω : ObservationPath T) => gaussianPaperPopulationScore lag T ω.1)
      atTop (id : ℝ → ℝ) observationLaw (gaussianReal 0 (if lag then 26/25 else 11)) := by
  have h := gaussianPaperPopulationScore_tendsto lag
  refine ⟨fun T => ((gaussianPaperPopulationScore_measurable lag T).comp measurable_fst).aemeasurable,
    aemeasurable_id, ?_⟩
  apply h.tendsto.congr
  intro T
  apply Subtype.ext
  change gaussianSeedLaw.map (gaussianPaperPopulationScore lag T) =
    (observationLaw T).map (gaussianPaperPopulationScore lag T ∘ Prod.fst)
  rw [← Measure.map_map (gaussianPaperPopulationScore_measurable lag T) measurable_fst,
    observationLaw_map_fst]

/-- Convergence in probability to a fixed value over the paper's
sample-size-dependent observation spaces. -/
def ObservationConvergesInProbability {E : Type*} [PseudoMetricSpace E]
    (X : (T : ℕ) → ObservationPath T → E) (x : E) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun T => (observationLaw T).real {ω | ε ≤ dist (X T ω) x}) atTop (𝓝 0)

theorem ObservationConvergesInProbability.map_at_const {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : (T : ℕ) → ObservationPath T → E} {x : E} {g : E → F}
    (hX : ObservationConvergesInProbability X x) (hg : ContinuousAt g x) :
    ObservationConvergesInProbability (fun T ω => g (X T ω)) (g x) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => measureReal_mono (μ := observationLaw T) ?_) (hX δ hδ)
  intro ω hw
  exact le_of_not_gt fun hn => (not_lt_of_ge hw) (h hn)

theorem ObservationConvergesInProbability.pair_at_const {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : (T : ℕ) → ObservationPath T → E} {Y : (T : ℕ) → ObservationPath T → F}
    {x : E} {y : F} (hX : ObservationConvergesInProbability X x)
    (hY : ObservationConvergesInProbability Y y) :
    ObservationConvergesInProbability (fun T ω => (X T ω,Y T ω)) (x,y) := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => ?_) (by simpa only [add_zero] using (hX ε hε).add (hY ε hε))
  have h := measureReal_union_le (μ := observationLaw T)
    {ω | ε ≤ dist (X T ω) x} {ω | ε ≤ dist (Y T ω) y}
  simpa only [Prod.dist_eq, le_max_iff, Set.ofPred_or] using h

theorem observationAlignedLagMoment_tendsto (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations)
    (lag : ℕ) (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1)
    (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ObservationLagMomentRate fit₁ fit₂ R₁ R₂ lag) :
    ObservationConvergesInProbability (observationAlignedLagMoment fit₁ fit₂ R₁ R₂ lag)
      (gaussianGammaLag lag) := by
  intro ε hε
  let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂ lag
  let B (T : ℕ) (ω : ObservationPath T) := gaussianPaperLagMoment lag T ω.1
  have hp : 0 < ε/2 := by positivity
  have h₁' := observationAlignedLagMoment_rootT fit₁ fit₂ R₁ R₂ lag h₁ h₂ hRate hp
  have h₂' := latentLagMoment_observation_tail lag hp
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using h₁'.add h₂')
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
  have hs : (1 : ℝ) ≤ Real.sqrt T := by
    have hc : (1 : ℝ) ≤ T := by exact_mod_cast hT
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hc
  let U := {ω | ε/2 ≤ Real.sqrt T * ‖A T ω-B T ω‖}
  let V := {ω | ε/2 ≤ ‖B T ω-gaussianGammaLag lag‖}
  have hsub : {ω | ε ≤ dist (A T ω) (gaussianGammaLag lag)} ⊆ U ∪ V := by
    intro ω hω
    simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]
    by_contra! hh
    have hsum := dist_triangle (A T ω) (B T ω) (gaussianGammaLag lag)
    simp only [dist_eq_norm_sub] at hsum
    have hb := le_mul_of_one_le_left (norm_nonneg (A T ω-B T ω)) hs
    change ε ≤ dist (A T ω) (gaussianGammaLag lag) at hω
    simp only [dist_eq_norm_sub] at hω
    linarith only [hsum,hb,hh.1,hh.2,hω]
  exact (measureReal_mono (μ := observationLaw T) hsub).trans (measureReal_union_le U V)

def observationAlignedResidual (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag T : ℕ)
    (ω : ObservationPath T) : M₄ :=
  observationAlignedLagMoment fit₁ fit₂ R₁ R₂ (lag+1) T ω -
    Matrix.diagonal autoregression * observationAlignedLagMoment fit₁ fit₂ R₁ R₂ lag T ω

theorem observationAlignedResidual_rootT_error
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : ℕ)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ObservationLagMomentRate fit₁ fit₂ R₁ R₂ lag)
    (hRate' : ObservationLagMomentRate fit₁ fit₂ R₁ R₂ (lag+1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (observationLaw T).real {ω | ε ≤ Real.sqrt T *
      ‖observationAlignedResidual fit₁ fit₂ R₁ R₂ lag T ω - gaussianPaperResidual lag T ω.1‖})
      atTop (𝓝 0) := by
  let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂
  let B := Matrix.diagonal autoregression
  let c := max (1 : ℝ) ‖B‖
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have h := observationAlignedLagMoment_rootT fit₁ fit₂ R₁ R₂ lag h₁ h₂ hRate
    (ε := ε/(2*c)) (by positivity)
  have h' := observationAlignedLagMoment_rootT fit₁ fit₂ R₁ R₂ (lag+1) h₁ h₂ hRate'
    (ε := ε/2) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => ?_) (by simpa only [add_zero] using h'.add h)
  let g (ω : ObservationPath T) := A lag T ω-gaussianPaperLagMoment lag T ω.1
  let y (ω : ObservationPath T) := A (lag+1) T ω-gaussianPaperLagMoment (lag+1) T ω.1
  let U := {ω | ε/2 ≤ Real.sqrt T*‖y ω‖}
  let V := {ω | ε/(2*c) ≤ Real.sqrt T*‖g ω‖}
  have hsub : {ω | ε ≤ Real.sqrt T *
      ‖observationAlignedResidual fit₁ fit₂ R₁ R₂ lag T ω-gaussianPaperResidual lag T ω.1‖} ⊆ U ∪ V := by
    intro ω hw
    simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]
    by_contra! ho
    have he : observationAlignedResidual fit₁ fit₂ R₁ R₂ lag T ω-gaussianPaperResidual lag T ω.1 =
        y ω-B*g ω := by
      simp only [observationAlignedResidual, gaussianPaperResidual, A, B, g, y, Matrix.mul_sub]
      abel
    have hnorm : ‖y ω-B*g ω‖ ≤ ‖y ω‖+c*‖g ω‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl ((Matrix.frobenius_norm_mul B _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    change ε ≤ Real.sqrt T *
      ‖observationAlignedResidual fit₁ fit₂ R₁ R₂ lag T ω-gaussianPaperResidual lag T ω.1‖ at hw
    rw [he] at hw
    have hupper := hw.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    rw [mul_add, mul_left_comm (Real.sqrt T) c] at hupper
    have hb := mul_lt_mul_of_pos_left ho.2 hc
    have hcε : c*(ε/(2*c)) = ε/2 := by field_simp [hc.ne']
    rw [hcε] at hb
    linarith only [hupper,ho.1,hb]
  exact (measureReal_mono (μ := observationLaw T) hsub).trans (measureReal_union_le U V)

theorem observationAlignedResidual_boundedInProbability
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : ℕ)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ObservationLagMomentRate fit₁ fit₂ R₁ R₂ lag)
    (hRate' : ObservationLagMomentRate fit₁ fit₂ R₁ R₂ (lag+1)) :
    BoundedInProbability observationLaw
      (fun T ω => Real.sqrt T * ‖observationAlignedResidual fit₁ fit₂ R₁ R₂ lag T ω‖) := by
  intro δ hδ
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨M,hM,h⟩ := latentResidual_observation_boundedInProbability lag (δ/2) hδ'
  have hErr := observationAlignedResidual_rootT_error fit₁ fit₂ R₁ R₂ lag h₁ h₂ hRate hRate' hM
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [h, hErr.eventually_lt_const hδ'] with T ht he
  let E := observationAlignedResidual fit₁ fit₂ R₁ R₂ lag T
  let E₀ (ω : ObservationPath T) := gaussianPaperResidual lag T ω.1
  let A := {ω | M < |Real.sqrt T * ‖E₀ ω‖|}
  let D := {ω | M ≤ Real.sqrt T * ‖E ω-E₀ ω‖}
  have hsub : {ω | 2*M < |Real.sqrt T * ‖E ω‖|} ⊆ A ∪ D := by
    intro ω hw
    simp only [A,D,Set.mem_union,Set.mem_ofPred_eq,abs_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    by_contra! ho
    have hnorm : ‖E ω‖ ≤ ‖E ω-E₀ ω‖+‖E₀ ω‖ := by
      simpa only [dist_eq_norm_sub,sub_zero] using dist_triangle (E ω) (E₀ ω) 0
    have hupper := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg (T : ℝ))
    rw [mul_add] at hupper
    change 2*M < |Real.sqrt T * ‖E ω‖| at hw
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hw
    linarith only [hupper,ho.1,ho.2,hw]
  have hu := (measureReal_mono (μ := observationLaw T) hsub).trans (measureReal_union_le A D)
  change (observationLaw T).real A ≤ δ/2 at ht
  change (observationLaw T).real D < δ/2 at he
  exact hu.trans (by linarith only [ht,he])

theorem observationAlignedLagMoment_singular_prob_tendsto
    (X : (T : ℕ) → ObservationPath T → M₄) (lag : ℕ)
    (hX : ObservationConvergesInProbability X (gaussianGammaLag lag)) :
    Tendsto (fun T => (observationLaw T).real {ω | ¬ IsUnit (X T ω).det}) atTop (𝓝 0) := by
  let d := (gaussianGammaLag lag).det
  have hn : d ≠ 0 := isUnit_iff_ne_zero.mp (gaussianGammaLag_isUnit_det lag)
  have h := hX.map_at_const (g := Matrix.det) continuous_id.matrix_det.continuousAt
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => measureReal_mono (μ := observationLaw T) ?_)
    (h |d| (abs_pos.mpr hn))
  intro ω hw
  have hz : (X T ω).det = 0 :=
    not_ne_iff.mp (fun hn' => hw (isUnit_iff_ne_zero.mpr hn'))
  change |d| ≤ dist (X T ω).det d
  rw [hz, Real.dist_eq, zero_sub, abs_neg]

private theorem observationAlignedMetric_tendsto
    (X : (T : ℕ) → ObservationPath T → M₄)
    (hX : ObservationConvergesInProbability X gaussianGammaZero) :
    ObservationConvergesInProbability (fun T ω => (X T ω)⁻¹) gaussianGammaZero⁻¹ := by
  apply hX.map_at_const (g := Inv.inv)
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀
    (isUnit_iff_ne_zero.mp gaussianGammaZero_isUnit_det)

/-- A global argmin selection computed from the estimated factors in the
observed coordinates. The exact criterion uses denominator \(T\). -/
def ObservationPaperGlobalFit (fit₁ fit₂ : LoadingFits) (lag : Bool) (L R : Rotations) : Prop :=
  let k : ℕ := if lag then 1 else 0
  ∀ (T : ℕ) (ω : ObservationPath T),
    let x := estimatedFactorVector fit₁ fit₂ T ω
    let M := paperLagMoment x T 0
    let G := paperLagMoment x T k
    let Y := paperLagMoment x T (k+1)
    IsUnit M.det → IsUnit G.det → normalizedProjectionMinimizer G Y M⁻¹ (L T ω) (R T ω)

set_option maxHeartbeats 950000 in
private theorem observationAlignedGlobalFit_inputs
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : Bool) (L R : Rotations)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k)
    (hFit : ObservationPaperGlobalFit fit₁ fit₂ lag L R) :
    let k : ℕ := if lag then 1 else 0
    let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂
    let P (T : ℕ) (ω : ObservationPath T) :=
      alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)
    ObservationConvergesInProbability (fun T ω => (A k T ω,A (k+1) T ω,(A 0 T ω)⁻¹))
      (gaussianGammaLag k,Matrix.diagonal autoregression*gaussianGammaLag k,gaussianGammaZero⁻¹) ∧
    Tendsto (fun T => (observationLaw T).real {ω | ¬ (((A 0 T ω)⁻¹)ᵀ = (A 0 T ω)⁻¹ ∧
      normalizedProjectionMinimizer (A k T ω) (A (k+1) T ω) (A 0 T ω)⁻¹ (P T ω).1 (P T ω).2 ∧
      0 ≤ (P T ω).1 0 0)}) atTop (𝓝 0) := by
  intro k A P
  let G := A k
  let Y := A (k+1)
  let C (T : ℕ) (ω : ObservationPath T) := (A 0 T ω)⁻¹
  have hk : k ≤ 2 := by dsimp only [k]; split <;> decide
  have hk' : k+1 ≤ 2 := by dsimp only [k]; split <;> decide
  have hZ := observationAlignedLagMoment_tendsto fit₁ fit₂ R₁ R₂ 0 h₁ h₂ (hRate 0 (by decide))
  have hG := observationAlignedLagMoment_tendsto fit₁ fit₂ R₁ R₂ k h₁ h₂ (hRate k hk)
  have hY := observationAlignedLagMoment_tendsto fit₁ fit₂ R₁ R₂ (k+1) h₁ h₂ (hRate (k+1) hk')
  have hC : ObservationConvergesInProbability C gaussianGammaZero⁻¹ := by
    exact observationAlignedMetric_tendsto (A 0) (by simpa only [gaussianGammaLag_zero] using hZ)
  have hYC : ObservationConvergesInProbability (fun T ω => (Y T ω,C T ω))
      (gaussianGammaLag (k+1),gaussianGammaZero⁻¹) :=
    ObservationConvergesInProbability.pair_at_const (E := M₄) (F := M₄) (X := Y) (Y := C) hY hC
  have hData : ObservationConvergesInProbability (fun T ω => (G T ω,Y T ω,C T ω))
      (gaussianGammaLag k,Matrix.diagonal autoregression*gaussianGammaLag k,gaussianGammaZero⁻¹) := by
    rw [← gaussianGammaLag_succ k]
    exact ObservationConvergesInProbability.pair_at_const (E := M₄) (F := M₄ × M₄)
      (X := G) (Y := fun T ω => (Y T ω,C T ω)) hG hYC
  have hS₀ := observationAlignedLagMoment_singular_prob_tendsto (A 0) 0 hZ
  have hSG := observationAlignedLagMoment_singular_prob_tendsto G k hG
  have hMin : Tendsto (fun T => (observationLaw T).real {ω | ¬ ((C T ω)ᵀ = C T ω ∧
      normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (P T ω).1 (P T ω).2 ∧
      0 ≤ (P T ω).1 0 0)}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun T => ?_) (by simpa only [add_zero] using hS₀.add hSG)
    let U := {ω | ¬ IsUnit (A 0 T ω).det}
    let V := {ω | ¬ IsUnit (G T ω).det}
    have hsub : {ω | ¬ ((C T ω)ᵀ = C T ω ∧
      normalizedProjectionMinimizer (G T ω) (Y T ω) (C T ω) (P T ω).1 (P T ω).2 ∧
      0 ≤ (P T ω).1 0 0)} ⊆ U ∪ V := by
      intro ω hw
      simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]
      by_contra! ho
      let x := estimatedFactorVector fit₁ fit₂ T ω
      have hA₀ : IsUnit (paperLagMoment x T 0).det := by
        rw [← observationAlignedLagMoment_det fit₁ fit₂ R₁ R₂ 0 T ω (h₁ T ω) (h₂ T ω)]
        exact ho.1
      have hA : IsUnit (paperLagMoment x T k).det := by
        rw [← observationAlignedLagMoment_det fit₁ fit₂ R₁ R₂ k T ω (h₁ T ω) (h₂ T ω)]
        exact ho.2
      have hs₀ : (paperLagMoment x T 0)ᵀ = paperLagMoment x T 0 := by
        simp [paperLagMoment, Matrix.transpose_sum, Matrix.transpose_vecMulVec]
      have hs : (C T ω)ᵀ = C T ω := by
        simp only [C,A,observationAlignedLagMoment,Matrix.transpose_nonsing_inv,Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [hs₀]
      apply hw
      exact ⟨hs,alignObservedCoefficientPair_minimizes _ _ _ _ (paperLagMoment x T k)
        (paperLagMoment x T (k+1)) (paperLagMoment x T 0) (h₁ T ω) (h₂ T ω) hA₀
        (hFit T ω hA₀ hA)⟩
    exact (measureReal_mono (μ := observationLaw T) hsub).trans (measureReal_union_le U V)
  exact ⟨hData,hMin⟩

/-- The aligned estimate from actual observations obeys the paper's
off-diagonal estimating equation at the root-sample-size scale, given the
first-stage moment bounds of Proposition 3. -/
theorem observationAlignedGlobalFit_rootT_remainder
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : Bool) (L R : Rotations)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k)
    (hFit : ObservationPaperGlobalFit fit₁ fit₂ lag L R) :
    let k : ℕ := if lag then 1 else 0
    let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂
    let P (T : ℕ) (ω : ObservationPath T) :=
      alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)
    ∀ ε > (0 : ℝ), Tendsto (fun T => (observationLaw T).real {ω | ε ≤ |Real.sqrt T *
      paperOffDiagonalRemainder lag (A k T ω) (A (k+1) T ω) (A 0 T ω)⁻¹
        (P T ω).1 (P T ω).2|}) atTop (𝓝 0) := by
  intro k A P ε hε
  let G := A k
  let Y := A (k+1)
  let C (T : ℕ) (ω : ObservationPath T) := (A 0 T ω)⁻¹
  have hk : k ≤ 2 := by dsimp only [k]; split <;> decide
  have hk' : k+1 ≤ 2 := by dsimp only [k]; split <;> decide
  obtain ⟨hData,hMin⟩ := observationAlignedGlobalFit_inputs fit₁ fit₂ R₁ R₂ lag L R h₁ h₂ hRate hFit
  exact normalizedProjectionMinimizer_offDiagonal_rootT_remainder observationLaw lag G Y C
    (fun T ω => (P T ω).1) (fun T ω => (P T ω).2) hData hMin
    (observationAlignedResidual_boundedInProbability fit₁ fit₂ R₁ R₂ k h₁ h₂
      (hRate k hk) (hRate (k+1) hk')) hε

/-- The fitted right coefficient in the aligned coordinates is consistent
for the exact objective computed from the observed factors. -/
theorem observationAlignedGlobalFit_right_tendsto
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : Bool) (L R : Rotations)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k)
    (hFit : ObservationPaperGlobalFit fit₁ fit₂ lag L R) :
    ObservationConvergesInProbability (fun T ω =>
      (alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)).2) rightTransition := by
  let k : ℕ := if lag then 1 else 0
  let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂
  let P (T : ℕ) (ω : ObservationPath T) :=
    alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)
  obtain ⟨hData,hMin⟩ := observationAlignedGlobalFit_inputs fit₁ fit₂ R₁ R₂ lag L R h₁ h₂ hRate hFit
  exact normalizedProjectionMinimizer_right_tail_tendsto observationLaw lag (A k) (A (k+1))
    (fun T ω => (A 0 T ω)⁻¹) (fun T ω => (P T ω).1) (fun T ω => (P T ω).2) hData hMin

/-- The signed score of the actual observed weighted projection, evaluated
at the witness transition in the aligned coordinates. -/
def observationAlignedSampleScore (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations)
    (lag : Bool) (T : ℕ) (ω : ObservationPath T) : ℝ :=
  let k : ℕ := if lag then 1 else 0
  let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂
  let W := (A 0 T ω)⁻¹ * (A k T ω)ᵀ
  Real.sqrt T * (observationAlignedResidual fit₁ fit₂ R₁ R₂ k T ω * W *
    (paperOffDiagonalTangent rightTransition)ᵀ).trace

private theorem ObservationConvergesInProbability.abs_le {X Y : (T : ℕ) → ObservationPath T → ℝ}
    (hY : ObservationConvergesInProbability Y 0)
    (h : ∀ T ω, |X T ω| ≤ |Y T ω|) : ObservationConvergesInProbability X 0 := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun T => measureReal_mono (μ := observationLaw T) ?_) (hY ε hε)
  intro ω hω
  change ε ≤ dist (X T ω) 0 at hω
  change ε ≤ dist (Y T ω) 0
  simpa only [Real.dist_eq,sub_zero] using
    (show ε ≤ |X T ω| by simpa only [Real.dist_eq,sub_zero] using hω).trans (h T ω)

private theorem observationErrors_add
    (X Y : (T : ℕ) → ObservationPath T → ℝ)
    (hX : ObservationConvergesInProbability X 0) (hY : ObservationConvergesInProbability Y 0) :
    ObservationConvergesInProbability (fun T ω => X T ω+Y T ω) 0 := by
  let f (p : ℝ × ℝ) := p.1+p.2
  have hf : Continuous f := continuous_fst.add continuous_snd
  have hPair := ObservationConvergesInProbability.pair_at_const (E := ℝ) (F := ℝ)
    (X := X) (Y := Y) (x := 0) (y := 0) hX hY
  have h := ObservationConvergesInProbability.map_at_const (E := ℝ × ℝ) (F := ℝ)
    (X := fun T ω => (X T ω,Y T ω)) (x := (0,0)) (g := f) hPair hf.continuousAt
  simpa only [f,add_zero] using h

set_option maxHeartbeats 950000 in
/-- First-stage errors and replacement of the random sample weight both
vanish in the score at its root-sample-size scale. -/
theorem observationAlignedSampleScore_error_tendsto
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : Bool)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k) :
    ObservationConvergesInProbability (fun T ω =>
      observationAlignedSampleScore fit₁ fit₂ R₁ R₂ lag T ω -
        gaussianPaperPopulationScore lag T ω.1) 0 := by
  let k : ℕ := if lag then 1 else 0
  let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂
  let E := observationAlignedResidual fit₁ fit₂ R₁ R₂ k
  let E₀ (T : ℕ) (ω : ObservationPath T) := gaussianPaperResidual k T ω.1
  let W (T : ℕ) (ω : ObservationPath T) := (A 0 T ω)⁻¹*(A k T ω)ᵀ
  let W₀ := gaussianGammaZero⁻¹*(gaussianGammaLag k)ᵀ
  let D := paperOffDiagonalTangent rightTransition
  have hk : k ≤ 2 := by dsimp only [k]; split <;> decide
  have hk' : k+1 ≤ 2 := by dsimp only [k]; split <;> decide
  have hG := observationAlignedLagMoment_tendsto fit₁ fit₂ R₁ R₂ k h₁ h₂ (hRate k hk)
  have hZ := observationAlignedLagMoment_tendsto fit₁ fit₂ R₁ R₂ 0 h₁ h₂ (hRate 0 (by decide))
  let C (T : ℕ) (ω : ObservationPath T) := (A 0 T ω)⁻¹
  have hC : ObservationConvergesInProbability C gaussianGammaZero⁻¹ :=
    observationAlignedMetric_tendsto (A 0) (by simpa only [gaussianGammaLag_zero] using hZ)
  have hp : ObservationConvergesInProbability (fun T ω => (C T ω,A k T ω))
      (gaussianGammaZero⁻¹,gaussianGammaLag k) :=
    ObservationConvergesInProbability.pair_at_const (E := M₄) (F := M₄)
      (X := C) (Y := A k) (x := gaussianGammaZero⁻¹) (y := gaussianGammaLag k) hC hG
  let f (p : M₄ × M₄) := p.1*p.2ᵀ
  have hf : Continuous f := continuous_fst.matrix_mul continuous_snd.matrix_transpose
  have hW : ObservationConvergesInProbability W W₀ :=
    ObservationConvergesInProbability.map_at_const (E := M₄ × M₄) (F := M₄)
      (X := fun T ω => (C T ω,A k T ω)) (x := (gaussianGammaZero⁻¹,gaussianGammaLag k))
      (g := f) hp hf.continuousAt
  let U (T : ℕ) (ω : ObservationPath T) := Real.sqrt T * ((E T ω-E₀ T ω)*W₀*Dᵀ).trace
  let V (T : ℕ) (ω : ObservationPath T) := Real.sqrt T * (E T ω*(W T ω-W₀)*Dᵀ).trace
  let N (T : ℕ) (ω : ObservationPath T) := Real.sqrt T * ‖E T ω-E₀ T ω‖
  have hN : ObservationConvergesInProbability N 0 := by
    intro ε hε
    have he (T : ℕ) (ω : ObservationPath T) : dist (N T ω) 0 = N T ω := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    simpa only [he,N] using observationAlignedResidual_rootT_error fit₁ fit₂ R₁ R₂ k
      h₁ h₂ (hRate k hk) (hRate (k+1) hk') hε
  have hUScaled : ObservationConvergesInProbability (fun T ω => N T ω*(‖W₀‖*‖D‖)) 0 := by
    let g (z : ℝ) := z*(‖W₀‖*‖D‖)
    have hc : Continuous g := continuous_id.mul continuous_const
    simpa only [g,zero_mul] using ObservationConvergesInProbability.map_at_const
      (E := ℝ) (F := ℝ) (X := N) (x := 0) (g := g) hN hc.continuousAt
  have hU : ObservationConvergesInProbability U 0 := hUScaled.abs_le fun T ω => by
    have h := mul_le_mul_of_nonneg_left (trace_triple_abs_le (E T ω-E₀ T ω) W₀ D)
      (Real.sqrt_nonneg (T : ℝ))
    rw [abs_of_nonneg (show 0 ≤ N T ω*(‖W₀‖*‖D‖) by dsimp [N]; positivity)]
    simpa only [U,N,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc] using h
  let X (T : ℕ) (ω : ObservationPath T) := Real.sqrt T * ‖E T ω‖
  let Q (T : ℕ) (ω : ObservationPath T) := ‖W T ω-W₀‖*‖D‖
  have hQ : ObservationConvergesInProbability Q 0 := by
    let g (Z : M₄) := ‖Z-W₀‖*‖D‖
    have hc : Continuous g := (continuous_id.sub continuous_const).norm.mul continuous_const
    simpa only [g,sub_self,norm_zero,zero_mul] using ObservationConvergesInProbability.map_at_const
      (E := M₄) (F := ℝ) (X := W) (x := W₀) (g := g) hW hc.continuousAt
  have hX : BoundedInProbability observationLaw X :=
    observationAlignedResidual_boundedInProbability fit₁ fit₂ R₁ R₂ k h₁ h₂ (hRate k hk) (hRate (k+1) hk')
  have hV : ObservationConvergesInProbability V 0 :=
    real_tail_tendsto_zero_of_abs_le_mul_bounded observationLaw X Q V hX hQ fun T ω => by
      have h := mul_le_mul_of_nonneg_left (trace_triple_abs_le (E T ω) (W T ω-W₀) D)
        (Real.sqrt_nonneg (T : ℝ))
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _) : 0 ≤ X T ω),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _) : 0 ≤ Q T ω)]
      simpa only [V,X,Q,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc] using h
  have hh (T : ℕ) (ω : ObservationPath T) :
      observationAlignedSampleScore fit₁ fit₂ R₁ R₂ lag T ω - gaussianPaperPopulationScore lag T ω.1 =
        U T ω+V T ω := by
    change Real.sqrt T*(E T ω*W T ω*Dᵀ).trace - Real.sqrt T*(E₀ T ω*W₀*Dᵀ).trace =
      Real.sqrt T*((E T ω-E₀ T ω)*W₀*Dᵀ).trace + Real.sqrt T*(E T ω*(W T ω-W₀)*Dᵀ).trace
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
    ring
  simpa only [hh] using observationErrors_add U V hU hV

set_option maxHeartbeats 650000 in
/-- The fitted coordinate times its fitted curvature is asymptotically
equivalent to the latent Gaussian score on the actual observation space. -/
theorem observationAlignedGlobalFit_score_error
    (fit₁ fit₂ : LoadingFits) (R₁ R₂ : Rotations) (lag : Bool) (L R : Rotations)
    (h₁ : ∀ T ω, (R₁ T ω)ᵀ*R₁ T ω = 1) (h₂ : ∀ T ω, (R₂ T ω)ᵀ*R₂ T ω = 1)
    (hRate : ∀ k ≤ 2, ObservationLagMomentRate fit₁ fit₂ R₁ R₂ k)
    (hFit : ObservationPaperGlobalFit fit₁ fit₂ lag L R) :
    ObservationConvergesInProbability (fun T ω =>
      let p := alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)
      Real.sqrt T * p.1 0 1 * paperOffDiagonalCurvature lag p.2 -
        gaussianPaperPopulationScore lag T ω.1) 0 := by
  let k : ℕ := if lag then 1 else 0
  let A := observationAlignedLagMoment fit₁ fit₂ R₁ R₂
  let P (T : ℕ) (ω : ObservationPath T) :=
    alignObservedCoefficientPair (R₁ T ω) (R₂ T ω) (L T ω) (R T ω)
  let U (T : ℕ) (ω : ObservationPath T) := Real.sqrt T *
    paperOffDiagonalRemainder lag (A k T ω) (A (k+1) T ω) (A 0 T ω)⁻¹ (P T ω).1 (P T ω).2
  let V (T : ℕ) (ω : ObservationPath T) := observationAlignedSampleScore fit₁ fit₂ R₁ R₂ lag T ω -
    gaussianPaperPopulationScore lag T ω.1
  have hU : ObservationConvergesInProbability U 0 := by
    intro ε hε
    simpa only [Real.dist_eq,sub_zero,U] using
      observationAlignedGlobalFit_rootT_remainder fit₁ fit₂ R₁ R₂ lag L R h₁ h₂ hRate hFit ε hε
  have hV : ObservationConvergesInProbability V 0 :=
    observationAlignedSampleScore_error_tendsto fit₁ fit₂ R₁ R₂ lag h₁ h₂ hRate
  have hh (T : ℕ) (ω : ObservationPath T) :
      Real.sqrt T * (P T ω).1 0 1 * paperOffDiagonalCurvature lag (P T ω).2 -
        gaussianPaperPopulationScore lag T ω.1 = U T ω+V T ω := by
    simp only [U,V,observationAlignedSampleScore,observationAlignedResidual,paperOffDiagonalRemainder,k,A]
    ring
  change ObservationConvergesInProbability (fun T ω =>
    Real.sqrt T * (P T ω).1 0 1 * paperOffDiagonalCurvature lag (P T ω).2 -
      gaussianPaperPopulationScore lag T ω.1) 0
  simpa only [hh] using observationErrors_add U V hU hV

end

end PoetFormal.DynamicMatrixFactor
