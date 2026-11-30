import PoetFormal.DCCIdentifiableFactor
import PoetFormal.DCCIdentifiableFactorOLS

/-! A concrete mixed panel with two independent scalar GARCH factor processes.
Its observed and latent loadings act on the raw, unnormalized data.
The noise process is an independent input so its covariance bound can
be taken directly from a fitted DCC noise construction. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology MeasureTheory Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

abbrev IdentifiableMixedBase (Ω : Type*) := (Ω × SeedPath 3) × JointBiasPath
abbrev IdentifiableMixedPath (Ω : Type*) := IdentifiableMixedBase Ω × (ℤ → Bool)

def identifiableMixedBaseLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (IdentifiableMixedBase Ω) := (μ.prod biasPathLaw).prod jointBiasLaw

instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (identifiableMixedBaseLaw μ) := by
  unfold identifiableMixedBaseLaw
  infer_instance

def identifiableMixedLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Measure (IdentifiableMixedPath Ω) := (identifiableMixedBaseLaw μ).prod observedSignPathLaw

instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (identifiableMixedLaw μ) := by
  unfold identifiableMixedLaw
  infer_instance

private def factorBaseLoadingNoise {Ω : Type*} (w : IdentifiableMixedBase Ω) : Ω := w.1.1

private theorem factorBaseNoiseLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (factorBaseLoadingNoise (Ω := Ω)) (identifiableMixedBaseLaw μ) μ :=
  (measurePreserving_fst (μ := μ) (ν := biasPathLaw)).comp
    (measurePreserving_fst (μ := μ.prod biasPathLaw) (ν := jointBiasLaw))

theorem identifiableMixedNoise_measurePreserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : MeasurePreserving (fun w : IdentifiableMixedPath Ω => w.1.1.1)
      (identifiableMixedLaw μ) μ :=
  (factorBaseNoiseLaw μ).comp (measurePreserving_fst (μ := identifiableMixedBaseLaw μ) (ν := observedSignPathLaw))

theorem identifiableMixedLatent_measurePreserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : MeasurePreserving (fun w : IdentifiableMixedPath Ω => w.1.2)
      (identifiableMixedLaw μ) jointBiasLaw :=
  (measurePreserving_snd (μ := μ.prod biasPathLaw) (ν := jointBiasLaw)).comp
    (measurePreserving_fst (μ := identifiableMixedBaseLaw μ) (ν := observedSignPathLaw))

theorem identifiableMixedObserved_measurePreserving {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : MeasurePreserving (fun w : IdentifiableMixedPath Ω => (w.2,w.1.1.2))
      (identifiableMixedLaw μ) jointBiasLaw := by
  have hA : MeasurePreserving (fun w : IdentifiableMixedBase Ω => w.1.2)
      (identifiableMixedBaseLaw μ) biasPathLaw :=
    (measurePreserving_snd (μ := μ) (ν := biasPathLaw)).comp
      (measurePreserving_fst (μ := μ.prod biasPathLaw) (ν := jointBiasLaw))
  exact (Measure.measurePreserving_swap (μ := biasPathLaw) (ν := observedSignPathLaw)).comp
    (hA.prod (MeasurePreserving.id observedSignPathLaw))

private def factorFinitePush {Ω : Type*} (T : ℕ) (w : IdentifiableMixedPath Ω) :
    IdentifiableMixedBase Ω × SignState T := (w.1, observedSignSample T w.2)

private theorem factorFinitePush_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℕ) : MeasurePreserving (factorFinitePush (Ω := Ω) T) (identifiableMixedLaw μ)
      ((identifiableMixedBaseLaw μ).prod (uniformOn (Set.univ : Set (SignState T)))) :=
  (MeasurePreserving.id (identifiableMixedBaseLaw μ)).prod
    ⟨observedSignSample_measurable T, observedSignSample_law T⟩

def identifiablePanelAmplitude {Ω : Type*} {T : ℕ} (w : IdentifiableMixedBase Ω) (t : Fin T) : ℝ :=
  biasVaryingReturn ((t.val : ℤ)+1) w.1.2 0

def identifiablePanelLatent {Ω : Type*} {T : ℕ} (w : IdentifiableMixedBase Ω) (t : Fin T) : ℝ :=
  identifiableLatentFactor 0 ((t.val : ℤ)+1) w.2

def identifiablePanelObserved {Ω : Type*} {T : ℕ} (w : IdentifiableMixedPath Ω) (t : Fin T) : ℝ :=
  identifiableFactor 0 ((t.val : ℤ)+1) (w.2,w.1.1.2)

theorem identifiablePanelObserved_eq_signed {Ω : Type*} {T : ℕ} (w : IdentifiableMixedPath Ω) :
    identifiablePanelObserved (T := T) w = factorSignedScore (identifiablePanelAmplitude w.1)
      (observedSignSample T w.2) := rfl

def identifiableMixedPanel {Ω : Type*} {N T : ℕ} (Z : Ω → Matrix (Fin T) (Fin N) ℝ)
    (a b : Fin N → ℝ) (w : IdentifiableMixedPath Ω) : Matrix (Fin T) (Fin N) ℝ :=
  Z w.1.1.1 + Matrix.vecMulVec (identifiablePanelLatent w.1) b + Matrix.vecMulVec (identifiablePanelObserved w) a

private theorem panelAmplitude_sq_bounds {Ω : Type*} {T : ℕ} (w : IdentifiableMixedBase Ω) (t : Fin T) :
    (1/50 : ℝ) ≤ (identifiablePanelAmplitude w t)^2 ∧ (identifiablePanelAmplitude w t)^2 ≤ 2 := by
  simpa only [identifiablePanelAmplitude, identifiableFactor_sq] using
    identifiableFactor_sq_bounds 0 ((t.val : ℤ)+1) ((fun _ => true), w.1.2)

private theorem panelLatent_sq_bounds {Ω : Type*} {T : ℕ} (w : IdentifiableMixedBase Ω) (t : Fin T) :
    (1/50 : ℝ) ≤ (identifiablePanelLatent w t)^2 ∧ (identifiablePanelLatent w t)^2 ≤ 3 := by
  have h := identifiableFactor_sq_bounds 0 ((t.val : ℤ)+1) w.2
  simp only [identifiablePanelLatent, identifiableLatentFactor, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/4)]
  constructor <;> linarith only [h.1,h.2]

private theorem panelAmplitude_measurable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (t : Fin T) :
    Measurable (fun w : IdentifiableMixedBase Ω => identifiablePanelAmplitude w t) :=
  (((measurable_pi_apply (0 : Fin 2)).comp (biasVaryingReturn_measurable _)).comp measurable_snd).comp measurable_fst

private theorem panelLatent_measurable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (t : Fin T) :
    Measurable (fun w : IdentifiableMixedBase Ω => identifiablePanelLatent w t) :=
  (measurable_const.mul (identifiableFactor_measurable 0 _)).comp measurable_snd

private theorem real_preimage_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} [IsProbabilityMeasure ν] {g : Ω → E}
    (h : MeasurePreserving g μ ν) (A : Set E) : μ.real (g ⁻¹' A) ≤ ν.real A := by
  have hh := Measure.le_map_apply (μ := μ) h.measurable.aemeasurable A
  rw [h.map_eq] at hh
  exact ENNReal.toReal_mono (measure_ne_top _ _) hh

theorem identifiableMixedPanel_overlap_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 0 < T) :
    (identifiableMixedLaw μ).real {w | (1/2 : ℝ) ≤
      |dccScoreOverlap (factorNormalizedScore (identifiablePanelObserved (T := T) w))
        (factorNormalizedScore (identifiablePanelLatent w.1))|} ≤ 262144/(T : ℝ) := by
  let A := {w : IdentifiableMixedBase Ω × SignState T | (1/2 : ℝ) ≤
    |dccScoreOverlap (factorNormalizedScore (factorSignedScore (identifiablePanelAmplitude w.1) w.2))
      (factorNormalizedScore (identifiablePanelLatent w.1))|}
  have h := normalizedFactor_overlap_tail (identifiableMixedBaseLaw μ) hT
    identifiablePanelAmplitude identifiablePanelLatent panelAmplitude_measurable panelLatent_measurable
    (fun w t => ⟨(panelAmplitude_sq_bounds w t).1,(panelAmplitude_sq_bounds w t).2.trans (by norm_num)⟩)
    panelLatent_sq_bounds
  exact (real_preimage_le (factorFinitePush_law μ T) A).trans h

/-- In the same time-series model, the observed design and the normalized
latent factor both have identifiable nonconstant GARCH marginals. The
rank failure probability is controlled only by the noise Gram tail plus
an explicit (1/T) term. -/
theorem identifiableMixedPanel_rank_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N T : ℕ} (hNT : N ≤ T) (hT : 6 ≤ T)
    (Z : Ω → Matrix (Fin T) (Fin N) ℝ) (a b : Fin N → ℝ) (K : ℝ)
    (hb : 100*(dccRankOneDominance*K) ≤ ∑ j, (b j)^2) :
    (identifiableMixedLaw μ).real {w | ∃ n, dccEdgeIterations
      (factorRawOLSResidual (identifiableMixedPanel Z a b w) (identifiablePanelObserved w)) 2 (n+1) ≠ some 1} ≤
      μ.real {z | K < ‖dccColumnGram (Z z)‖} + 262144/(T : ℝ) := by
  let base := identifiableMixedBaseLaw μ
  let z (w : IdentifiableMixedBase Ω) := Z w.1.1
  let v (w : IdentifiableMixedBase Ω) := identifiablePanelAmplitude (T := T) w
  let f (w : IdentifiableMixedBase Ω) := identifiablePanelLatent (T := T) w
  let A := {w : IdentifiableMixedBase Ω × SignState T |
    let x := factorSignedScore (v w.1) w.2
    ∃ n, dccEdgeIterations (factorRawOLSResidual (z w.1+Matrix.vecMulVec (f w.1) b+Matrix.vecMulVec x a) x)
      2 (n+1) ≠ some 1}
  have h := factorRawOLS_rank_failure_tail base hNT hT z v f a b panelAmplitude_measurable panelLatent_measurable
    (fun w t => ⟨(panelAmplitude_sq_bounds w t).1,(panelAmplitude_sq_bounds w t).2.trans (by norm_num)⟩)
    panelLatent_sq_bounds K hb
  have hn := real_preimage_le (factorBaseNoiseLaw μ) {w | K < ‖dccColumnGram (Z w)‖}
  exact (real_preimage_le (factorFinitePush_law μ T) A).trans (h.trans (add_le_add hn le_rfl))

/-- On any coordinate having zero true latent loading the observable OLS
coefficient has the claimed error bound in the concrete factor panel. -/
theorem identifiableMixedPanel_loading_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N T : ℕ} (hT : 0 < T)
    (Z : Ω → Matrix (Fin T) (Fin N) ℝ) (a b : Fin N → ℝ) (i : Fin N) (hi : b i = 0)
    (M δ : ℝ) (hZ : ∀ w t, |Z w t i| ≤ M) (hmZ : ∀ t, Measurable (fun w => Z w t i)) (hδ : 0 < δ) :
    (identifiableMixedLaw μ).real {w | δ ≤ |factorRawOLS (identifiableMixedPanel Z a b w)
      (identifiablePanelObserved w) i-a i|} ≤ (100*M)^2/((T : ℝ)*δ^2) := by
  let base := identifiableMixedBaseLaw μ
  let v (w : IdentifiableMixedBase Ω) := identifiablePanelAmplitude (T := T) w
  let e (w : IdentifiableMixedBase Ω) (t : Fin T) := Z w.1.1 t i
  let y (w : IdentifiableMixedBase Ω × SignState T) :=
    Z w.1.1.1+Matrix.vecMulVec (identifiablePanelLatent w.1) b+Matrix.vecMulVec (factorSignedScore (v w.1) w.2) a
  let A := {w : IdentifiableMixedBase Ω × SignState T | δ ≤ |factorRawOLS (y w)
    (factorSignedScore (v w.1) w.2) i-a i|}
  have h := factorRawOLS_product_tail base hT v e M δ panelAmplitude_measurable
    (fun t => ((hmZ t).comp measurable_fst).comp measurable_fst) panelAmplitude_sq_bounds
    (fun w t => hZ w.1.1 t) hδ y i (a i) (by
      intro w t
      simp only [y, e, Matrix.add_apply, Matrix.vecMulVec_apply, hi, mul_zero, add_zero, add_comm])
  exact (real_preimage_le (factorFinitePush_law μ T) A).trans h

private theorem panelObserved_rms_ne {Ω : Type*} {T : ℕ} (ht : 0 < T) (w : IdentifiableMixedPath Ω) :
    factorScoreRms (identifiablePanelObserved (T := T) w) ≠ 0 := by
  rw [identifiablePanelObserved_eq_signed, factorSignedScore_rms]
  have h := (factorScoreRms_bounds ht _ (panelAmplitude_sq_bounds (T := T) w.1)).1
  intro hz
  rw [hz] at h
  norm_num at h

theorem identifiableMixedPanel_sofar_protected {Ω : Type*} {N T : ℕ} (hT : 0 < T)
    (Z : Ω → Matrix (Fin T) (Fin N) ℝ) (a b : Fin N → ℝ) (i : Fin N) (hi : b i = 0)
    (M : ℝ) (hM : 0 ≤ M) (hZ : ∀ w t, |Z w t i| ≤ M) (w : IdentifiableMixedPath Ω)
    {η : ℝ} (hη : (T:ℝ)*M ≤ η) {bHat : Fin N → ℝ} {fHat : Fin T → ℝ}
    (hMin : IsRankOneSofarMin (factorRawOLSResidual (identifiableMixedPanel Z a b w) (identifiablePanelObserved w))
      η bHat fHat) :
    bHat i = 0 ∧ ∀ t, factorRawOLSResidual (identifiableMixedPanel Z a b w) (identifiablePanelObserved w) t i -
      fHat t*bHat i = Z w.1.1.1 t i - identifiablePanelObserved w t*
        (factorRawOLS (identifiableMixedPanel Z a b w) (identifiablePanelObserved w) i-a i) := by
  refine factorRawOLS_sofar_protected hT _ _ _ (panelObserved_rms_ne hT w) i _ ?_ hM (hZ w.1.1.1) hη hMin
  intro t
  simp only [identifiableMixedPanel, Matrix.add_apply, Matrix.vecMulVec_apply, hi, mul_zero, add_zero, add_comm]

/-- Finite-sample uniform-over-dates extraction error. The event includes
every possible SOFAR global solution, so that sample-dependent selection
of its sign or of the minimizer is allowed. -/
theorem identifiableMixedPanel_residual_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N T : ℕ} (hT : 0 < T)
    (Z : Ω → Matrix (Fin T) (Fin N) ℝ) (a b : Fin N → ℝ) (i : Fin N) (hi : b i = 0)
    (M δ : ℝ) (hM : 0 ≤ M) (hZ : ∀ w t, |Z w t i| ≤ M) (hmZ : ∀ t, Measurable (fun w => Z w t i))
    (hδ : 0 < δ) (η : ℝ) (hη : (T:ℝ)*M ≤ η) :
    (identifiableMixedLaw μ).real {w |
      let U := factorRawOLSResidual (identifiableMixedPanel Z a b w) (identifiablePanelObserved w)
      ∃ bHat fHat, IsRankOneSofarMin U η bHat fHat ∧ ∃ t, δ ≤ |U t i-fHat t*bHat i-Z w.1.1.1 t i|} ≤
      (100*M)^2/((T : ℝ)*(δ/2)^2) := by
  have hL := identifiableMixedPanel_loading_tail μ hT Z a b i hi M (δ/2) hZ hmZ (half_pos hδ)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hL
  rintro w ⟨bHat, fHat, hMin, t, ht⟩
  have hh := (identifiableMixedPanel_sofar_protected hT Z a b i hi M hM hZ w hη hMin).2 t
  let Δ := factorRawOLS (identifiableMixedPanel Z a b w) (identifiablePanelObserved w) i-a i
  have hE : δ ≤ |identifiablePanelObserved w t| * |Δ| := by
    rw [hh, sub_sub_cancel_left, abs_neg, abs_mul] at ht
    exact ht
  have hObs : |identifiablePanelObserved w t| ≤ 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (identifiableFactor_sq_bounds 0 ((t.val : ℤ)+1) (w.2,w.1.1.2)).2.trans (by norm_num)
  change δ/2 ≤ |Δ|
  linarith only [hE, mul_le_mul_of_nonneg_right hObs (abs_nonneg Δ)]

/-- A fixed signal loading suffices at the penalty used to eliminate the
protected rows, despite random scale in both factors. -/
theorem identifiableMixedPanel_sofar_nonzero {Ω : Type*} {N T : ℕ} (hT : 0 < T)
    (Z : Ω → Matrix (Fin T) (Fin N) ℝ) (a b : Fin N → ℝ) (i : Fin N) (M : ℝ)
    (hM : 0 < M) (hZ : ∀ w t, |Z w t i| ≤ M) (hb : 32*M ≤ b i) (w : IdentifiableMixedPath Ω)
    (hq : |dccScoreOverlap (factorNormalizedScore (identifiablePanelObserved (T := T) w))
      (factorNormalizedScore (identifiablePanelLatent w.1))| ≤ 1/2)
    {bHat : Fin N → ℝ} {fHat : Fin T → ℝ}
    (hMin : IsRankOneSofarMin (factorRawOLSResidual (identifiableMixedPanel Z a b w) (identifiablePanelObserved w))
      ((T:ℝ)*M) bHat fHat) : bHat ≠ 0 := by
  let f := identifiablePanelLatent (T := T) w.1
  have hf := (factorScoreRms_bounds hT f (panelLatent_sq_bounds w.1)).1
  have hf0 : (1/8 : ℝ) ≤ factorScoreRms f := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/8) (Real.sqrt_nonneg _)).mp
    exact (by norm_num : (1/8 : ℝ)^2 ≤ 1/50).trans hf
  have hfpos : 0 < factorScoreRms f := (by norm_num : (0:ℝ) < 1/8).trans_le hf0
  apply factorRawOLS_sofar_nonzero hT (Z w.1.1.1) _ f a b (panelObserved_rms_ne hT w)
    hfpos.ne' i M hM (hZ w.1.1.1) _ hq hMin
  calc
    4*M = (1/8)*(32*M) := by ring
    _ ≤ _ := mul_le_mul hf0 hb (by positivity) hfpos.le

/-- For any parameters in the whole fitting box, the initialized observed
variance is uniformly bounded at all dates of this raw factor sample. -/
theorem identifiableFactor_fittedVariance_le (i : Fin 2) (w : JointBiasPath) (θ : MarginalQmlParam) (n : ℕ) :
    marginalQmlVariance θ (identifiableFactorQmlPath i w) n ≤ 3 := by
  induction n with
  | zero => norm_num [marginalQmlVariance]
  | succ n ih =>
    rw [marginalQmlVariance]
    have hx := (identifiableFactor_sq_bounds i ((n : ℤ)+1) w).2
    change (identifiableFactorQmlPath i w n)^2 ≤ 2 at hx
    have ha := mul_le_mul θ.property.2.2.1 hx (sq_nonneg _) (by norm_num)
    have hv₀ := (by norm_num : (0:ℝ) ≤ 1/4).trans (marginalQmlVariance_floor θ (identifiableFactorQmlPath i w) n)
    have hb := mul_le_mul θ.property.2.2.2 ih hv₀ (by norm_num)
    linarith only [θ.property.2.1, ha, hb]

/-- In dimension one the DCC normalization removes its positive raw
scalar, so the correlation likelihood has no pairwise parameter. -/
theorem identifiableFactor_scalarCorrelation (Q : Matrix (Fin 1) (Fin 1) ℝ) (hq : 0 < Q 0 0) :
    conditionalCovariance (fun _ => 1) Q = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [conditionalCovariance, diagonalScale, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.one_apply_eq]
  have h := Real.sq_sqrt hq.le
  field_simp [(Real.sqrt_pos.mpr hq).ne']
  exact h.symm

private theorem scalarFactorContribution_norm {k : ℕ} (v : Fin k → ℝ) (s δ : ℝ)
    (hs : |s| ≤ 3) (hδ : 0 ≤ δ) (hv : ∀ j, |v j| ≤ δ) :
    ‖s • Matrix.vecMulVec v v‖ ≤ (k : ℝ)*(3*δ^2) := by
  have hEntry (i j : Fin k) : |(s • Matrix.vecMulVec v v) i j| ≤ 3*δ^2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, abs_mul]
    rw [pow_two]
    exact mul_le_mul hs (mul_le_mul (hv i) (hv j) (abs_nonneg _) hδ)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  apply matrix_opNorm_le_of_row_col_bounds _ (by positivity)
  · intro i
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hEntry i j
  · intro j
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hEntry i j

/-- The estimated observable covariance term of (3.15), on any fixed
set of rows with zero loading in both true factors, converges to zero.
The bound even allows arbitrary data-dependent marginal coefficients
in the compact fitting box. -/
theorem identifiableMixedPanel_factorTerm_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N T k : ℕ} (hT : 0 < T)
    (Z : Ω → Matrix (Fin T) (Fin N) ℝ) (a b : Fin N → ℝ) (row : Fin k → Fin N)
    (hA : ∀ j, a (row j) = 0) (hB : ∀ j, b (row j) = 0) (M δ : ℝ) (hδ : 0 < δ)
    (hZ : ∀ j w t, |Z w t (row j)| ≤ M) (hmZ : ∀ j t, Measurable (fun w => Z w t (row j)))
    (fit : IdentifiableMixedPath Ω → MarginalQmlParam) :
    (identifiableMixedLaw μ).real {w |
      let v (j : Fin k) := factorRawOLS (identifiableMixedPanel Z a b w) (identifiablePanelObserved w) (row j)
      let H := marginalQmlVariance (fit w) (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T
      (k : ℝ)*(3*δ^2) < ‖H • Matrix.vecMulVec v v‖}
      ≤ (k : ℝ)*((100*M)^2/((T : ℝ)*δ^2)) := by
  let P := identifiableMixedLaw μ
  let v (w : IdentifiableMixedPath Ω) (j : Fin k) :=
    factorRawOLS (identifiableMixedPanel Z a b w) (identifiablePanelObserved w) (row j)
  let H (w : IdentifiableMixedPath Ω) :=
    marginalQmlVariance (fit w) (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T
  let A (j : Fin k) := {w | δ ≤ |v w j|}
  have hH (w : IdentifiableMixedPath Ω) : |H w| ≤ 3 := by
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans (marginalQmlVariance_floor _ _ _))]
    exact identifiableFactor_fittedVariance_le 0 _ _ _
  have hTail (j : Fin k) : P.real (A j) ≤ (100*M)^2/((T : ℝ)*δ^2) := by
    have h := identifiableMixedPanel_loading_tail μ hT Z a b (row j) (hB j) M δ (hZ j) (hmZ j) hδ
    simpa only [hA j, sub_zero] using h
  refine (measureReal_mono (s₂ := ⋃ j, A j) ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le A).trans ?_)
  · intro w hw
    by_contra hNo
    have hSmall (j : Fin k) : |v w j| ≤ δ := (lt_of_not_ge (fun h => hNo (Set.mem_iUnion.mpr ⟨j,h⟩))).le
    exact (not_lt_of_ge (scalarFactorContribution_norm (v w) (H w) δ (hH w) hδ.le hSmall)) hw
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hTail j

/-- On the protected block the actual covariance aggregator is the fitted
observable contribution plus the residual block. This holds for every
latent volatility fit whenever its SOFAR loadings vanish there. -/
theorem identifiableMixedPanel_principal_total {N k : ℕ} (row : Fin k → Fin N)
    (v b : Fin N → ℝ) (s : ℝ) (F : Matrix (Fin 1) (Fin 1) ℝ) (E : Matrix (Fin N) (Fin N) ℝ)
    (hb : ∀ j, b (row j) = 0) :
    (epoetCovariance (Matrix.of (fun i (_ : Fin 1) => v i)) (Matrix.of (fun i (_ : Fin 1) => b i))
      (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) F E).submatrix row row =
      s • Matrix.vecMulVec (v ∘ row) (v ∘ row) + E.submatrix row row := by
  ext i j
  simp [epoetCovariance, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, hb]
  ring

end
end PoetFormal.DCC
