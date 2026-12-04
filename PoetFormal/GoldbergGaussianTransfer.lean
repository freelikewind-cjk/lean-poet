import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Pi
import PoetFormal.PortfolioAsymptotic

/-! Transfer of an infinite nonnegative data loss from white noise to the
one-factor Gaussian observation law. No distribution of eigenvectors is assumed here. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace PoetFormal.Goldberg
noncomputable section

variable {ι : Type*} [Fintype ι]

def white (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => gaussianReal 0 1)
instance : IsProbabilityMeasure (white ι) := by unfold white; infer_instance

def shifted (d : ι → ℝ) := Measure.pi fun i => gaussianReal (d i) 1
def jointPDF (d x : ι → ℝ) := ∏ i, gaussianPDFReal (d i) 1 (x i)

theorem jointPDF_measurable (d : ι → ℝ) : Measurable (jointPDF d) := by
  unfold jointPDF; fun_prop
theorem jointPDF_pos (d x : ι → ℝ) : 0 < jointPDF d x :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

theorem shifted_density (d : ι → ℝ) :
    shifted d = volume.withDensity (fun x => ENNReal.ofReal (jointPDF d x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hh : ∀ i, Integrable (gaussianPDFReal (d i) 1) (volume.restrict (s i)) :=
    fun i => (integrable_gaussianPDFReal _ _).restrict
  change (∫⁻ x, ENNReal.ofReal (jointPDF d x)
    ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  unfold jointPDF
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hh)
    (.of_forall fun x => (jointPDF_pos d x).le)]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg fun x => gaussianPDFReal_nonneg (d i) 1 x)]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _ one_ne_zero _).symm

private theorem pdf_shift (x d : ℝ) : gaussianPDFReal d 1 x =
    gaussianPDFReal 0 1 x * Real.exp (-d^2/2+x*d) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
  congr 2
  ring

private theorem joint_shift (d x : ι → ℝ) :
    jointPDF d x = jointPDF 0 x *
      (Real.exp (-(∑ i, (d i)^2)/2) * Real.exp (∑ i, x i * d i)) := by
  unfold jointPDF
  simp_rw [pdf_shift (d := d _) (x := x _)]
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Real.exp_add, Finset.sum_add_distrib]
  rw [← Finset.sum_div,Finset.sum_neg_distrib]
  rfl

theorem symmetric_density_bound (d x : ι → ℝ) :
    Real.exp (-(∑ i, (d i)^2)/2)*jointPDF 0 x ≤ jointPDF d x + jointPDF (-d) x := by
  rw [joint_shift d,joint_shift (-d)]
  simp only [Pi.neg_apply,neg_sq,mul_neg,Finset.sum_neg_distrib]
  let a := ∑ i, x i*d i
  have h : 1 ≤ Real.exp a + Real.exp (-a) := by
    rcases le_total 0 a with ha|ha
    · linarith [Real.one_le_exp ha,Real.exp_pos (-a)]
    · linarith [Real.one_le_exp (neg_nonneg.mpr ha),Real.exp_pos a]
  have hh := mul_le_mul_of_nonneg_left h
    (mul_nonneg (jointPDF_pos 0 x).le (Real.exp_pos (-(∑ i, (d i)^2)/2)).le)
  dsimp [a] at hh
  linarith only [show jointPDF 0 x*Real.exp (-(∑ i,(d i)^2)/2) ≤
    jointPDF 0 x*(Real.exp (-(∑ i,(d i)^2)/2)*Real.exp (∑ i,x i*d i)) +
    jointPDF 0 x*(Real.exp (-(∑ i,(d i)^2)/2)*Real.exp (-(∑ i,x i*d i))) by
      simpa only [mul_one,mul_add,mul_assoc] using hh,
    mul_comm (Real.exp (-(∑ i, (d i)^2)/2)) (jointPDF 0 x)]

theorem symmetric_shift_dominates (d : ι → ℝ) :
    ENNReal.ofReal (Real.exp (-(∑ i,(d i)^2)/2)) • white ι ≤ shifted d + shifted (-d) := by
  refine Measure.le_iff.mpr ?_
  intro A hA
  change (_ • shifted (0 : ι → ℝ)) A ≤ _
  rw [Measure.smul_apply,Measure.add_apply,shifted_density,shifted_density,shifted_density,
    withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA,smul_eq_mul,
    ← lintegral_const_mul _ (jointPDF_measurable _).ennreal_ofReal,
    ← lintegral_add_left (jointPDF_measurable _).ennreal_ofReal]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (jointPDF_pos d x).le (jointPDF_pos (-d) x).le]
  exact ENNReal.ofReal_le_ofReal (symmetric_density_bound d x)

theorem shifted_pair_infinite (d : ι → ℝ) (F : (ι → ℝ) → ℝ≥0∞)
    (h : ∫⁻ y, F y ∂white ι = ∞) :
    (∫⁻ y, F y ∂shifted d) + (∫⁻ y, F y ∂shifted (-d)) = ∞ := by
  have hle := lintegral_mono' (symmetric_shift_dominates d) (le_refl F)
  rw [lintegral_smul_measure,smul_eq_mul,h,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)),
    lintegral_add_measure] at hle
  exact top_unique hle


theorem white_translate (d : ι → ℝ) :
    MeasurePreserving (fun y : ι → ℝ => y+d) (white ι) (shifted d) := by
  refine ⟨by fun_prop,?_⟩
  change (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
    (fun y i => (fun x : ℝ => x+d i) (y i)) = _
  rw [Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun i (x : ℝ) => x+d i) (fun i => (measurable_id.add_const (d i)).aemeasurable)]
  simp [shifted,gaussianReal_map_add_const]

theorem white_neg : MeasurePreserving (fun y : ι → ℝ => -y) (white ι) (white ι) := by
  refine ⟨by fun_prop,?_⟩
  change (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
    (fun y i => (fun x : ℝ => -x) (y i)) = _
  rw [Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  simp only [gaussianReal_map_neg,neg_zero,white]

/-- Any odd measurable factor shift of an independent symmetric white Gaussian
panel retains every infinite nonnegative white-noise moment. -/
theorem white_to_factor {κ : Type*} [Fintype κ] (D : (κ → ℝ) → (ι → ℝ))
    (hD : Measurable D) (hodd : ∀ x, D (-x) = -D x)
    (F : (ι → ℝ) → ℝ≥0∞) (hm : Measurable F)
    (hf : ∫⁻ y, F y ∂white ι = ∞) :
    ∫⁻ xy, F (xy.2+D xy.1) ∂(white κ).prod (white ι) = ∞ := by
  let f := fun x : κ → ℝ => ∫⁻ y, F (y+D x) ∂white ι
  have hmeas : Measurable (fun xy : (κ → ℝ) × (ι → ℝ) => F (xy.2+D xy.1)) :=
    hm.comp (measurable_snd.add (hD.comp measurable_fst))
  have hfm : Measurable f := hmeas.lintegral_prod_right'
  have hsum (x : κ → ℝ) : f x + f (-x) = ∞ := by
    dsimp [f]
    rw [hodd, (white_translate _).hasLaw.lintegral_comp hm.aemeasurable,
      (white_translate _).hasLaw.lintegral_comp hm.aemeasurable]
    exact shifted_pair_infinite _ _ hf
  have hinf : (∫⁻ x, f x ∂white κ) + (∫⁻ x, f x ∂white κ) = ∞ := by
    calc
      _ = (∫⁻ x, f x ∂white κ) + ∫⁻ x, f (-x) ∂white κ := by
        rw [white_neg.hasLaw.lintegral_comp hfm.aemeasurable]
      _ = ∫⁻ x, f x + f (-x) ∂white κ := (lintegral_add_left hfm _).symm
      _ = ∞ := by simp_rw [hsum]; simp
  rw [lintegral_prod _ hmeas.aemeasurable]
  exact (ENNReal.add_eq_top.mp hinf).elim id id

end
end PoetFormal.Goldberg
