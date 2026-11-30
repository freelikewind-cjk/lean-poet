import PoetFormal.DCCExtractedResidualRefit
import PoetFormal.DCCSignedFactorOLS
import PoetFormal.DCCMixedCovariance

/-! The rank-one extraction and both residual fitting stages run under one
joint law of the observed factor and the varying residual process. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology MeasureTheory

namespace PoetFormal.DCC

noncomputable section

abbrev JointBiasPath := (ℤ → Bool) × SeedPath 3

def jointBiasLaw : Measure JointBiasPath := observedSignPathLaw.prod biasPathLaw

instance : IsProbabilityMeasure jointBiasLaw := by
  unfold jointBiasLaw
  infer_instance

def jointSofarResidualSample {N : ℕ → ℕ} (rows : ∀ n, Fin 2 → Fin (N n))
    (Y : ∀ n, SeedPath 3 → SignState n → Matrix (Fin n) (Fin (N n)) ℝ)
    (b : ∀ n, SeedPath 3 → SignState n → Fin (N n) → ℝ)
    (f : ∀ n, SeedPath 3 → SignState n → Fin n → ℝ)
    (n : ℕ) (w : JointBiasPath) (t : Fin n) (i : Fin 2) : ℝ :=
  let s := observedSignSample n w.1
  scalarFactorOLSResidual (Y n w.2 s) (signVector s) t (rows n i) -
    f n w.2 s t*b n w.2 s (rows n i)

private theorem jointTrueResidual_bound (t : ℤ) (ω : SeedPath 3) (i : Fin 2) :
    |biasVaryingReturn t ω i| ≤ 3/2 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num)

abbrev jointSignPast (t : ℤ) : MeasurableSpace (ℤ → Bool) :=
  Mixing.pastSigma (fun s (x : ℤ → Bool) => x s) (t-1)

/-- Information from past residuals and past observed factors, both strictly
before the period being forecast. -/
abbrev jointBiasPast (t : ℤ) : MeasurableSpace JointBiasPath :=
  @Prod.instMeasurableSpace (ℤ → Bool) (SeedPath 3) (jointSignPast t) (biasVaryingReturnPast t)

def encodedObservedFactor (s : Bool) : ℝ := if s then 1 else -1

def jointBiasProtectedObservation (a : Fin 2 → ℝ) (s : ℤ) (w : JointBiasPath) :
    Bool × (Fin 2 → ℝ) :=
  (w.1 s,fun i => encodedObservedFactor (w.1 s)*a i+biasVaryingReturn s w.2 i)

abbrev jointBiasObservedPast (a : Fin 2 → ℝ) (t : ℤ) : MeasurableSpace JointBiasPath :=
  Mixing.pastSigma (jointBiasProtectedObservation a) (t-1)

/-- At fixed population loadings each protected residual is recoverable
from the observed factor and protected response at the same past date. -/
theorem jointBiasObservedPast_eq (a : Fin 2 → ℝ) (t : ℤ) :
    jointBiasObservedPast a t = jointBiasPast t := by
  apply le_antisymm
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    change s ≤ t-1 at hs
    have hSign : Measurable[jointSignPast t] (fun x : ℤ → Bool => x s) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ≤ t-1) =>
        MeasurableSpace.comap (fun x : ℤ → Bool => x k) inferInstance) s hs)
    have hResidual : Measurable[biasVaryingReturnPast t] (biasVaryingReturn s) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ≤ t-1) =>
        MeasurableSpace.comap (biasVaryingReturn k) inferInstance) s hs)
    letI : MeasurableSpace JointBiasPath := jointBiasPast t
    have hx := hSign.comp (@measurable_fst _ _ (jointSignPast t) (biasVaryingReturnPast t))
    have hr := hResidual.comp (@measurable_snd _ _ (jointSignPast t) (biasVaryingReturnPast t))
    have hVal : Measurable[jointBiasPast t] (fun w : JointBiasPath => encodedObservedFactor (w.1 s)) :=
      (measurable_of_countable encodedObservedFactor).comp hx
    have hy : Measurable[jointBiasPast t] (fun w : JointBiasPath =>
        fun i => encodedObservedFactor (w.1 s)*a i+biasVaryingReturn s w.2 i) :=
      Measurable.of_eval fun i => (hVal.mul_const (a i)).add (hr.eval (a := i))
    exact (hx.prodMk hy).comap_le
  · letI : MeasurableSpace JointBiasPath := jointBiasObservedPast a t
    have hObs (s : ℤ) (hs : s ≤ t-1) :
        Measurable[jointBiasObservedPast a t] (jointBiasProtectedObservation a s) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ≤ t-1) =>
        MeasurableSpace.comap (jointBiasProtectedObservation a k) inferInstance) s hs)
    have hx (s : ℤ) (hs : s ≤ t-1) :
        Measurable[jointBiasObservedPast a t] (fun w : JointBiasPath => w.1 s) := (hObs s hs).fst
    have hr (s : ℤ) (hs : s ≤ t-1) :
        Measurable[jointBiasObservedPast a t] (fun w : JointBiasPath => biasVaryingReturn s w.2) := by
      apply Measurable.of_eval
      intro i
      have hVal : Measurable[jointBiasObservedPast a t] (fun w : JointBiasPath =>
          encodedObservedFactor (w.1 s)) := (measurable_of_countable encodedObservedFactor).comp (hx s hs)
      have recover (w : JointBiasPath) : biasVaryingReturn s w.2 i =
          (jointBiasProtectedObservation a s w).2 i - encodedObservedFactor (w.1 s) * a i := by
        simp [jointBiasProtectedObservation]
      simp_rw [recover]
      exact ((hObs s hs).snd.eval (a := i)).sub (hVal.mul_const (a i))
    change MeasurableSpace.comap Prod.fst (jointSignPast t) ⊔
      MeasurableSpace.comap Prod.snd (biasVaryingReturnPast t) ≤ jointBiasObservedPast a t
    refine sup_le ?_ ?_
    · unfold jointSignPast Mixing.pastSigma
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro s
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro hs
      rw [MeasurableSpace.comap_comp]
      exact (hx s hs).comap_le
    · unfold biasVaryingReturnPast Mixing.pastSigma
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro s
      rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro hs
      rw [MeasurableSpace.comap_comp]
      exact (hr s hs).comap_le

def jointBiasConditionalCovariance (a : Fin 2 → ℝ) (t : ℤ) (w : JointBiasPath) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    jointBiasLaw[(fun z => biasVaryingReturn t z.2 i*biasVaryingReturn t z.2 j) | jointBiasObservedPast a t] w -
      jointBiasLaw[(fun z => biasVaryingReturn t z.2 i) | jointBiasObservedPast a t] w *
      jointBiasLaw[(fun z => biasVaryingReturn t z.2 j) | jointBiasObservedPast a t] w

theorem jointSignPast_le (t : ℤ) : jointSignPast t ≤ (inferInstance : MeasurableSpace (ℤ → Bool)) :=
  iSup_le fun s => iSup_le fun _ => (measurable_pi_apply s).comap_le

theorem jointReturnPast_le (t : ℤ) :
    biasVaryingReturnPast t ≤ (inferInstance : MeasurableSpace (SeedPath 3)) := by
  rw [biasVaryingReturnPast_eq]
  exact (biasShockPast_le t).trans (seedPast_le 3 t)

theorem jointTrueResidual_integrable (t : ℤ) (i : Fin 2) :
    Integrable (fun z => biasVaryingReturn t z i) biasPathLaw :=
  (integrable_const (3/2 : ℝ)).mono'
    ((measurable_pi_apply i).comp (biasVaryingReturn_measurable t)).aestronglyMeasurable
    (.of_forall fun z => by simpa using jointTrueResidual_bound t z i)

theorem jointTrueResidual_pair_integrable (t : ℤ) (i j : Fin 2) :
    Integrable (fun z => biasVaryingReturn t z i*biasVaryingReturn t z j) biasPathLaw := by
  apply (integrable_const (9/4 : ℝ)).mono'
    (((measurable_pi_apply i).comp (biasVaryingReturn_measurable t)).mul
      ((measurable_pi_apply j).comp (biasVaryingReturn_measurable t))).aestronglyMeasurable
  refine .of_forall fun z => ?_
  change ‖biasVaryingReturn t z i * biasVaryingReturn t z j‖ ≤ (9/4 : ℝ)
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul (jointTrueResidual_bound t z i) (jointTrueResidual_bound t z j)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem jointTrueCovariance_measurable (t : ℤ) (i j : Fin 2) :
    Measurable[biasVaryingReturnPast t] (fun z => biasVaryingCovariance t z i j) := by
  rw [biasVaryingReturnPast_eq]
  simp_rw [biasVaryingCovariance_apply]
  exact (((biasVaryingVariance_measurable_past t i).sqrt).mul
    ((biasVaryingVariance_measurable_past t j).sqrt)).mul
    (biasTrueCovariance_measurable_past t i j)

theorem jointBiasPast_le (t : ℤ) : jointBiasPast t ≤ (inferInstance : MeasurableSpace JointBiasPath) :=
  sup_le_sup (MeasurableSpace.comap_mono (jointSignPast_le t))
    (MeasurableSpace.comap_mono (jointReturnPast_le t))

theorem jointBiasResidual_condMean (t : ℤ) (i : Fin 2) :
    jointBiasLaw[(fun w => biasVaryingReturn t w.2 i) | jointBiasPast t] =ᵐ[jointBiasLaw] fun _ => 0 :=
  condExp_snd_pairedInformation observedSignPathLaw biasPathLaw (jointSignPast_le t) (jointReturnPast_le t)
    (jointTrueResidual_integrable t i) stronglyMeasurable_const (biasVaryingReturn_condMean t i)

theorem jointBiasResidual_condSecond (t : ℤ) (i j : Fin 2) :
    jointBiasLaw[(fun w => biasVaryingReturn t w.2 i*biasVaryingReturn t w.2 j) | jointBiasPast t]
      =ᵐ[jointBiasLaw] fun w => biasVaryingCovariance t w.2 i j :=
  condExp_snd_pairedInformation observedSignPathLaw biasPathLaw (jointSignPast_le t) (jointReturnPast_le t)
    (jointTrueResidual_pair_integrable t i j) (jointTrueCovariance_measurable t i j).stronglyMeasurable
    (biasVaryingReturn_condCovariance t i j)

/-- Adding the independent observed-factor history preserves the true
conditional covariance of the protected residual pair. -/
theorem jointBiasConditionalCovariance_eq (a : Fin 2 → ℝ) (t : ℤ) :
    jointBiasConditionalCovariance a t =ᵐ[jointBiasLaw]
      fun w => biasVaryingCovariance t w.2 := by
  filter_upwards [ae_all_iff.mpr (jointBiasResidual_condMean t),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (jointBiasResidual_condSecond t i))] with w hm hc
  ext i j
  simp only [jointBiasConditionalCovariance,jointBiasObservedPast_eq,Matrix.of_apply,
    hm i,hm j,hc i j,zero_mul,sub_zero]

set_option maxHeartbeats 800000 in
/-- Both residual fitting stages are run after the actual OLS and rank-one
SOFAR global fit, on the same sample under the joint factor/noise law. -/
theorem jointSofarResidualRefit_terminal_risk
    (N : ℕ → ℕ) (rows : ∀ n, Fin 2 → Fin (N n))
    (Y : ∀ n, SeedPath 3 → SignState n → Matrix (Fin n) (Fin (N n)) ℝ) (a : Fin 2 → ℝ)
    (hY : ∀ n ω s i (t : Fin n), Y n ω s t (rows n i) =
      signVector s t*a i+biasVaryingReturn ((t.val : ℤ)+1) ω i)
    (η : ℕ → ℝ) (hη : ∀ n : ℕ, (n : ℝ)*(3/2) ≤ η n)
    (b : ∀ n, SeedPath 3 → SignState n → Fin (N n) → ℝ)
    (f : ∀ n, SeedPath 3 → SignState n → Fin n → ℝ)
    (hMin : ∀ n ω s, IsRankOneSofarMin (scalarFactorOLSResidual (Y n ω s) (signVector s))
      (η n) (b n ω s) (f n ω s))
    (fit : BiasMarginalFit)
    (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n)
    (C : ℕ → JointBiasPath → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (pick : ℕ → JointBiasPath → CorrelationQmlParam)
    (hPick : ∀ n w, let x := jointSofarResidualSample rows Y b f n w
      let L := extractedResidualCorrelationLoss (extractedResidualMarginalParameters fit x)
        x (C n w) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (pick n w) ≤ L q) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c ≤ jointBiasLaw.real {w |
      let x := jointSofarResidualSample rows Y b f n w
      (1/16000 : ℝ) ≤ ‖(extractedResidualDccBlock (extractedResidualMarginalParameters fit x) x
        (C n w) (rate n) (pick n w)).covariance (n+1) -
        jointBiasConditionalCovariance a (↑(n+1) : ℤ) w‖} := by
  let e (n : ℕ) (ω : SeedPath 3) (i : Fin 2) (t : Fin n) :=
    biasVaryingReturn ((t.val : ℤ)+1) ω i
  have heM (n : ℕ) (i : Fin 2) (t : Fin n) : Measurable (fun ω => e n ω i t) :=
    (measurable_pi_apply i).comp (biasVaryingReturn_measurable _)
  obtain ⟨E,hE,hBound,hLim⟩ := signedProtectedResidual_extraction_condition biasPathLaw N rows Y a e
    hY heM (by norm_num : (0 : ℝ) ≤ 3/2) (fun _ ω i t => jointTrueResidual_bound _ ω i) η hη b f hMin
  have hSwap : MeasurePreserving Prod.swap jointBiasLaw (biasPathLaw.prod observedSignPathLaw) :=
    Measure.measurePreserving_swap
  have hProj : MeasurePreserving Prod.snd jointBiasLaw biasPathLaw := measurePreserving_snd
  let ε (n : ℕ) (w : JointBiasPath) := E n w.swap
  have hErr : TendstoInMeasure jointBiasLaw ε atTop (fun _ => 0) :=
    tendstoInMeasure_pullback_zero hSwap E hLim
  obtain ⟨c,hc,hLower⟩ := biasExtractedResidualRefit_terminal_risk_under_map jointBiasLaw Prod.snd hProj
    fit hFit (jointSofarResidualSample rows Y b f) ε (fun n w => hE n w.swap) hErr
    (fun n w j i => hBound n w.swap i j) C rate hC hr hRate pick hPick
  refine ⟨c,hc,?_⟩
  filter_upwards [hLower] with n hn
  let F (w : JointBiasPath) :=
    let x := jointSofarResidualSample rows Y b f n w
    (extractedResidualDccBlock (extractedResidualMarginalParameters fit x) x (C n w)
      (rate n) (pick n w)).covariance (n+1)
  let A := {w : JointBiasPath | (1/16000 : ℝ) ≤ ‖F w-biasVaryingCovariance (↑(n+1) : ℤ) w.2‖}
  let B := {w : JointBiasPath | (1/16000 : ℝ) ≤ ‖F w-jointBiasConditionalCovariance a (↑(n+1) : ℤ) w‖}
  have hAB : A =ᵐ[jointBiasLaw] B := by
    filter_upwards [jointBiasConditionalCovariance_eq a (↑(n+1) : ℤ)] with w hw
    simp only [A,B,Set.mem_ofPred_eq,hw]
  exact hn.trans_eq (measureReal_congr hAB)

end
end PoetFormal.DCC
