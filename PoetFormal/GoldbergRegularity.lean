import PoetFormal.GoldbergCounterexample

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace PoetFormal.Goldberg
noncomputable section

/-- In finite dimension every translated white Gaussian has the same null sets as white noise. -/
private theorem shifted_ae {ι : Type*} [Fintype ι] (d : ι → ℝ) {P : (ι → ℝ) → Prop}
    (h : ∀ᵐ x ∂white ι, P x) : ∀ᵐ x ∂shifted d, P x := by
  change ∀ᵐ x ∂shifted (0 : ι → ℝ), P x at h
  rw [shifted_density,ae_withDensity_iff (jointPDF_measurable 0).ennreal_ofReal] at h
  rw [shifted_density,ae_withDensity_iff (jointPDF_measurable d).ennreal_ofReal]
  filter_upwards [h] with x hx
  exact fun _ => hx (ENNReal.ofReal_ne_zero_iff.mpr (jointPDF_pos 0 x))

private theorem returns_ae (p : ℕ) {P : Flat p → Prop} (hm : MeasurableSet {x | P x})
    (h : ∀ᵐ y ∂white (Fin p × Fin 6), P y) : ∀ᵐ w ∂seedLaw, P (fun j => returns p w j.1 j.2) := by
  let D := fun (x : Fin 6 → ℝ) (j : Fin p × Fin 6) => loading j.1.val * x j.2
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hp : ∀ᵐ v ∂(white (Fin 6)).prod (white (Fin p × Fin 6)), P (v.2+D v.1) := by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_snd.add (hD.comp measurable_fst)) hm)).mpr
    exact .of_forall fun x => (white_translate (D x)).quasiMeasurePreserving.ae (shifted_ae (D x) h)
  filter_upwards [(finitePanelLaw p).quasiMeasurePreserving.ae hp] with w hw
  convert hw using 1
  funext j
  exact add_comm _ _

def regularStats (v : SpectralStats) := v.2.1 ≠ 1 ∧ v.1 ≠ v.2.1
private theorem regular_meas : MeasurableSet regularStats := by
  exact ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).compl).inter
    (measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)).compl

private theorem regular_sphere (k : ℕ) (m q s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    ∀ᵐ v ∂sphereLaw k, regularStats (sphereStats m q (s,v)) := by
  let σ := gaussianReal 0 1
  have : NullSingletonClass σ := nullSingletonClass_gaussianReal one_ne_zero
  have hn (c : ℝ) : ∀ᵐ x ∂σ, x ≠ c := compl_mem_ae_iff.mpr (measure_singleton c)
  have hg := (measurePreserving_eval (fun _ : Fin (k+1) => σ) 0).quasiMeasurePreserving.ae (hn 0)
  have hm : Measurable (fun v : SphereSeed k => sphereStats m q (s,v)) := by
    unfold sphereStats; fun_prop
  apply (Measure.ae_prod_iff_ae_ae (hm regular_meas)).mpr
  filter_upwards [hg] with g hg0
  let R := ∑ i, g i ^ 2
  have hR : 0 < R := lt_of_lt_of_le (sq_pos_of_ne_zero hg0)
    (Finset.single_le_sum (f := fun i => g i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
  let c := Real.sqrt (s*R/(1-s))
  have hc : c^2 = s*R/(1-s) := Real.sq_sqrt (by positivity)
  filter_upwards [hn c,hn (-c)] with x hx hy
  have hL : 0 < x^2+R := by positivity
  change (x/Real.sqrt (x^2+R))^2 ≠ 1 ∧ s ≠ (x/Real.sqrt (x^2+R))^2
  rw [div_pow,Real.sq_sqrt hL.le]
  constructor
  · intro he
    have := (div_eq_iff hL.ne').mp he
    linarith
  · intro he
    have he' := (div_eq_iff hL.ne').mp he.symm
    have hc' := (eq_div_iff (sub_ne_zero.mpr h1.ne')).mp hc
    have hsq : x^2 = c^2 := by apply mul_left_cancel₀ (sub_ne_zero.mpr h1.ne' : 1-s ≠ 0); nlinarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim hx hy

/-- The original divisions in (21) and (23) have nonzero denominators almost
surely in the actual single-factor market, including all arbitrarily large p. -/
theorem paper_denominators_regular (k : ℕ) (hk : 6 ≤ k+2) :
    ∀ᵐ w ∂seedLaw, let y := fun j : Fin (k+2) × Fin 6 => returns (k+2) w j.1 j.2
      regularStats (panelStats (by omega) (trueDirection (k+2)) y) := by
  obtain ⟨ν,hν,q,_,_,hs,hlaw⟩ := whiteSpectralLaw_of_six_le k hk
  let _ : IsProbabilityMeasure ν := hν
  let m : ℝ := ⟪trueDirection (k+2),normalizedBudget (k+2)⟫
  have hm : Measurable (sphereStats (k := k) m q) := by unfold sphereStats; fun_prop
  have ha : ∀ᵐ v ∂ν.prod (sphereLaw k), regularStats (sphereStats m q v) := by
    apply (Measure.ae_prod_iff_ae_ae (hm regular_meas)).mpr
    filter_upwards [hs] with s hS
    exact regular_sphere k m q s hS.1 hS.2
  have hb : ∀ᵐ v ∂(ν.prod (sphereLaw k)).map (sphereStats m q), regularStats v :=
    (ae_map_iff hm.aemeasurable regular_meas).mpr ha
  have hraw : Measurable (panelStats (by omega) (trueDirection (k+2))) :=
    (directionStats_meas k).comp (pos_meas k)
  apply returns_ae (k+2) (hraw regular_meas)
  apply (ae_map_iff hraw.aemeasurable regular_meas).mp
  rw [hlaw.map_eq]
  exact hb

end
end PoetFormal.Goldberg
