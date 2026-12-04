import PoetFormal.GoldbergGaussianTransfer
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial

open MeasureTheory ProbabilityTheory Set Filter
namespace PoetFormal.Goldberg
noncomputable section

private theorem polynomial_ae_nonzero_fin (n : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (w : Fin n → ℝ) (hw : MvPolynomial.eval w P ≠ 0) :
    ∀ᵐ y ∂white (Fin n), MvPolynomial.eval y P ≠ 0 := by
  classical
  induction n with
  | zero =>
    exact .of_forall fun y => (Subsingleton.elim y w) ▸ hw
  | succ n ih =>
    let Q := MvPolynomial.finSuccEquiv ℝ n P
    let t := Fin.tail w
    have hQ : Q.map (MvPolynomial.eval t) ≠ 0 := by
      intro h
      apply hw
      rw [← Fin.cons_self_tail w,MvPolynomial.eval_eq_eval_mv_eval']
      change (Q.map (MvPolynomial.eval t)).eval (w 0) = 0
      simp [h]
    obtain ⟨i,hi⟩ : ∃ i, (Q.map (MvPolynomial.eval t)).coeff i ≠ 0 := by
      by_contra! hh
      exact hQ (Polynomial.ext fun i => by simp [hh])
    rw [Polynomial.coeff_map] at hi
    have ht := ih (Q.coeff i) t hi
    have hcond : ∀ᵐ s ∂white (Fin n), ∀ᵐ x ∂gaussianReal 0 1,
        MvPolynomial.eval (Fin.cons x s) P ≠ 0 := by
      filter_upwards [ht] with s hs
      have hm : Q.map (MvPolynomial.eval s) ≠ 0 := by
        intro he
        have hi0 := congrArg (fun R : Polynomial ℝ => R.coeff i) he
        simp [Polynomial.coeff_map,hs] at hi0
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      have hr := (Polynomial.finite_setOfPred_isRoot hm).measure_zero (μ := gaussianReal 0 1)
      simp only [MvPolynomial.eval_eq_eval_mv_eval']
      exact compl_mem_ae_iff.mpr hr
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0
    have hc : Measurable fun v : ℝ × (Fin n → ℝ) => (Fin.cons v.1 v.2 : Fin (n+1) → ℝ) := by
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (measurable_fst : Measurable (@Prod.fst ℝ (Fin n → ℝ)))
      · simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd : Measurable (@Prod.snd ℝ (Fin n → ℝ)))
    have hmeas := (measurableSet_eq_fun (P.continuous_eval.measurable.comp hc)
      (measurable_const (a := (0:ℝ)))).compl
    have happ : ∀ᵐ v ∂(gaussianReal 0 1).prod (white (Fin n)),
        MvPolynomial.eval (Fin.cons v.1 v.2) P ≠ 0 :=
      (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hcond)
    have hy := he.quasiMeasurePreserving.ae happ
    filter_upwards [hy] with y hy
    have hcons : (Fin.cons (e y).1 (e y).2 : Fin (n+1) → ℝ) = y := by
      ext i
      refine Fin.cases (by rfl) (fun j => ?_) i
      change y ((0 : Fin (n+1)).succAbove j) = y j.succ
      simp
    exact hcons ▸ hy

/-- A polynomial with one nonzero value vanishes only on a null set of
independent standard normal coordinates, for any finite coordinate type. -/
theorem polynomial_ae_nonzero {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (w : ι → ℝ) (hw : MvPolynomial.eval w P ≠ 0) :
    ∀ᵐ y ∂white ι, MvPolynomial.eval y P ≠ 0 := by
  let e := Fintype.equivFin ι
  let Q := MvPolynomial.rename e P
  have hQ : MvPolynomial.eval (w ∘ e.symm) Q ≠ 0 := by
    simpa [Q,MvPolynomial.eval_rename,Function.comp_assoc] using hw
  have ha := polynomial_ae_nonzero_fin _ Q _ hQ
  have he := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) e
  filter_upwards [he.quasiMeasurePreserving.ae ha] with y hy
  simpa [Q,MvPolynomial.eval_rename,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft',Function.comp_def] using hy

end
end PoetFormal.Goldberg
