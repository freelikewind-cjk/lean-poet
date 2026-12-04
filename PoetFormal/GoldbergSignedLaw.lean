import PoetFormal.GoldbergSimpleSpectrum
import PoetFormal.GoldbergSphere

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace PoetFormal.Goldberg
noncomputable section

/-- Randomizing a sign is represented by averaging the two actual pushforward measures. -/
def pairLaw {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (P : Measure Ω) (f g : Ω → B) : Measure B := (2:ℝ≥0∞)⁻¹ • (P.map f + P.map g)

variable {Ω B C : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
theorem pairLaw_probability (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → B}
    (_hf : Measurable f) (_hg : Measurable g) : IsProbabilityMeasure (pairLaw P f g) := by
  constructor
  simp [pairLaw,Measure.smul_apply,Measure.add_apply,smul_eq_mul]
  rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem pairLaw_map (P : Measure Ω) {f g : Ω → B} (hf : Measurable f) (hg : Measurable g)
    {F : B → C} (hm : Measurable F) :
    (pairLaw P f g).map F = pairLaw P (F ∘ f) (F ∘ g) := by
  simp [pairLaw,Measure.map_smul _ hm.aemeasurable,Measure.map_add _ _ hm,Measure.map_map hm hf,Measure.map_map hm hg]

theorem pairLaw_same (P : Measure Ω) (f : Ω → B) : pairLaw P f f = P.map f := by
  simp only [pairLaw,← two_smul ℝ≥0∞ (P.map f),smul_smul]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]

theorem pairLaw_congr (P : Measure Ω) {f g f' g' : Ω → B}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (he : ∀ᵐ x ∂P, (f x = f' x ∧ g x = g' x) ∨ (f x = g' x ∧ g x = f' x)) :
    pairLaw P f g = pairLaw P f' g' := by
  unfold pairLaw
  congr 1
  apply (Measure.ext_iff_lintegral _).mpr
  intro F hm
  simp only [lintegral_add_measure, lintegral_map hm hf,lintegral_map hm hg,
    lintegral_map hm hf',lintegral_map hm hg']
  have h₁ : Measurable (fun x => F (f x)) := hm.comp hf
  have h₂ : Measurable (fun x => F (f' x)) := hm.comp hf'
  rw [← lintegral_add_left h₁, ← lintegral_add_left h₂]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rcases hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,add_comm]

variable (k : ℕ)

def sampleGap (y : (Flat (k+2))) := relativeGap (by omega : 0 < (k+2)) (toPanel y)
def sampleDirection (y : (Flat (k+2))) := leadingDirection (by omega : 0 < (k+2)) (toPanel y)
theorem sampleGap_meas : Measurable (sampleGap k) :=
  (gap_measurable _).comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t => measurable_pi_apply (i,t))
theorem sampleDirection_meas : Measurable (sampleDirection k) :=
  (leading_measurable _).comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t => measurable_pi_apply (i,t))

def positiveSample (y : (Flat (k+2))) := ((sampleGap k) y,(sampleDirection k) y)
def negativeSample (y : (Flat (k+2))) := ((sampleGap k) y,-(sampleDirection k) y)
theorem pos_meas : Measurable (positiveSample k) := (sampleGap_meas k).prodMk (sampleDirection_meas k)
theorem neg_meas : Measurable (negativeSample k) := (sampleGap_meas k).prodMk (sampleDirection_meas k).neg
def signedJoint := pairLaw (white (PanelIndex (k+2))) (positiveSample k) (negativeSample k)
instance : IsProbabilityMeasure (signedJoint k) := pairLaw_probability _ (pos_meas k) (neg_meas k)
def gapLaw := (white (PanelIndex (k+2))).map (sampleGap k)
instance : IsProbabilityMeasure (gapLaw k) := by unfold gapLaw; infer_instance

theorem signed_fst : (signedJoint k).map Prod.fst = (gapLaw k) := by
  rw [signedJoint,pairLaw_map _ (pos_meas k) (neg_meas k) measurable_fst]
  exact pairLaw_same _ (sampleGap k)

theorem gapLaw_range (hk : 6 ≤ k+2) : ∀ᵐ s ∂(gapLaw k), s ∈ Ioo (0:ℝ) 1 := by
  apply (ae_map_iff (sampleGap_meas k).aemeasurable measurableSet_Ioo).mpr
  filter_upwards [white_top_gap k hk] with y hy
  exact gap_strict_of_top y hy.1 hy.2

theorem signed_unit : ∀ᵐ v ∂(signedJoint k), ‖v.2‖ = 1 := by
  have hm : MeasurableSet {v : ℝ × (Asset (k+2)) | ‖v.2‖ = 1} :=
    measurableSet_eq_fun measurable_snd.norm measurable_const
  apply (Measure.ae_ennreal_smul_measure_iff (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0)).mpr
  apply (ae_add_measure_iff).mpr
  constructor
  · apply (ae_map_iff (pos_meas k).aemeasurable hm).mpr
    exact .of_forall fun y => leading_unit _ _
  · apply (ae_map_iff (neg_meas k).aemeasurable hm).mpr
    exact .of_forall fun y => (norm_neg _).trans (leading_unit _ _)

theorem signed_rotate (hk : 6 ≤ k+2) (U : Rot (k+2)) : (signedJoint k).map (Prod.map id U) = (signedJoint k) := by
  let T := Prod.map (id : ℝ → ℝ) U
  have hT : Measurable T := measurable_id.prodMap U.continuous.measurable
  have hp := rotate_preserving U
  have hQ : pairLaw (white (PanelIndex (k+2))) ((positiveSample k) ∘ rotate U) ((negativeSample k) ∘ rotate U) = (signedJoint k) := by
    unfold signedJoint pairLaw
    rw [← Measure.map_map (pos_meas k) hp.measurable,← Measure.map_map (neg_meas k) hp.measurable,hp.map_eq]
  rw [signedJoint,pairLaw_map _ (pos_meas k) (neg_meas k) hT]
  apply Eq.trans _ hQ
  apply pairLaw_congr _ (hT.comp (pos_meas k)) (hT.comp (neg_meas k)) ((pos_meas k).comp hp.measurable) ((neg_meas k).comp hp.measurable)
  filter_upwards [white_top_gap k hk] with y hy
  have hgap : (sampleGap k) (rotate U y) = (sampleGap k) y := gap_rotate _ U y
  have hdir : (sampleDirection k) (rotate U y) = U ((sampleDirection k) y) ∨ (sampleDirection k) (rotate U y) = -U ((sampleDirection k) y) := leading_rotate_sign U y (fun i hi => (hy.1 i hi).ne)
  rcases hdir with h|h
  · left; simp [T,positiveSample,negativeSample,hgap,h]
  · right; simp [T,positiveSample,negativeSample,hgap,h]

end
end PoetFormal.Goldberg
