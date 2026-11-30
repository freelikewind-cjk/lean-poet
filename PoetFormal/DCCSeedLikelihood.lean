import PoetFormal.DCCCopyLaw
import PoetFormal.ClippingTail
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact likelihood ratio and second moment for a finite block of DCC seeds.
Only the selection probability of a copy rather than an independent reset
changes with the parameter. -/

open MeasureTheory
open scoped ENNReal MeasureTheory BigOperators

namespace PoetFormal.DCC

noncomputable section

def copyProbability (a : CopyParameter) : ℝ := (a : ℝ) * (4/3)

theorem copyProbability_mem_Icc (a : CopyParameter) :
    copyProbability a ∈ Set.Icc (1/6 : ℝ) (1/3 : ℝ) := by
  unfold copyProbability
  exact ⟨by linarith [a.property.1], by linarith [a.property.2]⟩

/-- Density of one seed under a₁ relative to the same seed under a₀. -/
def copySeedLikelihood {N : ℕ} (a₀ a₁ : CopyParameter) (s : CopySeed N) : ℝ :=
  if s.1 = 0 then (1 - copyProbability a₁) / (1 - copyProbability a₀)
  else copyProbability a₁ / copyProbability a₀

theorem copySeedLikelihood_nonneg {N : ℕ} (a₀ a₁ : CopyParameter) (s : CopySeed N) :
    0 ≤ copySeedLikelihood a₀ a₁ s := by
  rcases copyProbability_mem_Icc a₀ with ⟨h₀, h₀'⟩
  rcases copyProbability_mem_Icc a₁ with ⟨h₁, h₁'⟩
  unfold copySeedLikelihood
  split <;> apply div_nonneg <;> linarith

theorem copySeedLikelihood_le_two {N : ℕ} (a₀ a₁ : CopyParameter) (s : CopySeed N) :
    copySeedLikelihood a₀ a₁ s ≤ 2 := by
  rcases copyProbability_mem_Icc a₀ with ⟨h₀, h₀'⟩
  rcases copyProbability_mem_Icc a₁ with ⟨h₁, h₁'⟩
  unfold copySeedLikelihood
  split <;> apply (div_le_iff₀ (by linarith)).2 <;> linarith

private theorem likelihood_mul_jumpMass {N : ℕ} (a₀ a₁ : CopyParameter) (s : CopySeed N) :
    copySeedLikelihood a₀ a₁ s * jumpMass a₀ s.1 = jumpMass a₁ s.1 := by
  have h₀ : 0 < (a₀ : ℝ) := lt_of_lt_of_le (by norm_num) a₀.property.1
  have hp₀ := (copyProbability_mem_Icc a₀).2
  cases hs : s.1 with
  | zero =>
    rw [copySeedLikelihood, ite_eq_left hs]
    change (1-copyProbability a₁) / (1-copyProbability a₀) * (1-copyProbability a₀) =
      1-copyProbability a₁
    exact div_mul_cancel₀ _ (by linarith)
  | succ k =>
    rw [copySeedLikelihood, ite_eq_right (by omega : s.1 ≠ 0)]
    simp only [copyProbability, jumpMass]
    field_simp [h₀.ne']

theorem copySeedMeasure_withDensity {N : ℕ} (a₀ a₁ : CopyParameter) :
    (copySeedMeasure N a₀).withDensity (fun s => ENNReal.ofReal (copySeedLikelihood a₀ a₁ s)) =
      copySeedMeasure N a₁ := by
  apply Measure.ext_of_singleton
  intro s
  rw [withDensity_apply _ (measurableSet_singleton s), lintegral_singleton]
  have hpair : ({s} : Set (CopySeed N)) = {s.1} ×ˢ {s.2} := by ext; simp [Prod.ext_iff]
  rw [hpair]
  simp only [copySeedMeasure, Measure.prod_prod, jumpMeasure_singleton, ← mul_assoc,
    ← ENNReal.ofReal_mul (copySeedLikelihood_nonneg a₀ a₁ s), likelihood_mul_jumpMass]

private theorem copySeedMeasure_real_continues {N : ℕ} (a : CopyParameter) :
    (copySeedMeasure N a).real (continueEvent N) = copyProbability a := by
  rw [Measure.real, copySeedMeasure_continues]
  exact ENNReal.toReal_ofReal (by linarith [(copyProbability_mem_Icc a).1] : 0 ≤ copyProbability a)

/-- Squared density moment, expressed in terms of the two Bernoulli probabilities. -/
theorem copySeedLikelihood_secondMoment {N : ℕ} (a₀ a₁ : CopyParameter) :
    (∫ s, (copySeedLikelihood (N := N) a₀ a₁ s)^2 ∂copySeedMeasure N a₀) =
      1 + (copyProbability a₁ - copyProbability a₀)^2 /
        (copyProbability a₀ * (1 - copyProbability a₀)) := by
  classical
  let μ := copySeedMeasure N a₀
  let p := copyProbability a₀
  let q := copyProbability a₁
  let E := continueEvent N
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) (copyProbability_mem_Icc a₀).1
  have hp' : 0 < 1-p := by dsimp [p]; linarith [(copyProbability_mem_Icc a₀).2]
  have he : μ.real E = p := copySeedMeasure_real_continues a₀
  have hc : μ.real Eᶜ = 1-p := by
    rw [measureReal_compl hE, he]; simp
  have hf : (fun s => (copySeedLikelihood a₀ a₁ s)^2) =
      E.piecewise (fun _ => (q/p)^2) (fun _ => ((1-q)/(1-p))^2) := by
    funext s
    by_cases h : s.1 = 0
    · have hs : s ∉ E := by simp [E, continueEvent, h]
      simp [copySeedLikelihood, h, Set.piecewise, hs, p, q]
    · have hs : s ∈ E := Nat.pos_of_ne_zero h
      simp [copySeedLikelihood, h, Set.piecewise, hs, p, q]
  rw [hf, integral_piecewise hE (integrable_const _).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, he, hc]
  change p * (q/p)^2 + (1-p)*((1-q)/(1-p))^2 = 1 + (q-p)^2/(p*(1-p))
  field_simp [hp.ne', hp'.ne']
  ring

def copyBlockMeasure (N m : ℕ) (a : CopyParameter) : Measure (Fin m → CopySeed N) :=
  Measure.pi (fun _ => copySeedMeasure N a)

instance (N m : ℕ) (a : CopyParameter) : IsProbabilityMeasure (copyBlockMeasure N m a) := by
  unfold copyBlockMeasure
  infer_instance

def copyBlockLikelihood {N m : ℕ} (a₀ a₁ : CopyParameter) (s : Fin m → CopySeed N) : ℝ :=
  ∏ k, copySeedLikelihood a₀ a₁ (s k)

theorem copyBlockLikelihood_nonneg {N m : ℕ} (a₀ a₁ : CopyParameter) (s : Fin m → CopySeed N) :
    0 ≤ copyBlockLikelihood a₀ a₁ s :=
  Finset.prod_nonneg fun k _ => copySeedLikelihood_nonneg a₀ a₁ (s k)

/-- Independence multiplies the densities, including for a block of length zero. -/
theorem copyBlockMeasure_withDensity {N m : ℕ} (a₀ a₁ : CopyParameter) :
    (copyBlockMeasure N m a₀).withDensity (fun s => ENNReal.ofReal (copyBlockLikelihood a₀ a₁ s)) =
      copyBlockMeasure N m a₁ := by
  apply Measure.ext_of_singleton
  intro s
  rw [withDensity_apply _ (measurableSet_singleton s), lintegral_singleton]
  have h k : ENNReal.ofReal (copySeedLikelihood a₀ a₁ (s k)) * copySeedMeasure N a₀ {s k} =
      copySeedMeasure N a₁ {s k} := by
    rw [← copySeedMeasure_withDensity a₀ a₁, withDensity_apply _ (measurableSet_singleton (s k)),
      lintegral_singleton]
  simp only [copyBlockMeasure, Measure.pi_singleton, copyBlockLikelihood]
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => copySeedLikelihood_nonneg a₀ a₁ (s k)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => h k

/-- Squared density moment for the independent seed block. -/
theorem copyBlockLikelihood_secondMoment {N m : ℕ} (a₀ a₁ : CopyParameter) :
    (∫ s, (copyBlockLikelihood (N := N) (m := m) a₀ a₁ s)^2 ∂copyBlockMeasure N m a₀) =
      (1 + (copyProbability a₁ - copyProbability a₀)^2 /
        (copyProbability a₀ * (1 - copyProbability a₀)))^m := by
  simp only [copyBlockLikelihood, ← Finset.prod_pow, copyBlockMeasure]
  rw [MeasureTheory.integral_fintype_prod_eq_pow (fun s : CopySeed N =>
    (copySeedLikelihood a₀ a₁ s)^2), Fintype.card_fin, copySeedLikelihood_secondMoment]

theorem copyBlockLikelihood_le {N m : ℕ} (a₀ a₁ : CopyParameter) (s : Fin m → CopySeed N) :
    copyBlockLikelihood a₀ a₁ s ≤ (2 : ℝ)^m := by
  calc
    _ ≤ ∏ _ : Fin m, (2 : ℝ) := Finset.prod_le_prod₀
      (fun k _ => copySeedLikelihood_nonneg a₀ a₁ (s k))
      (fun k _ => copySeedLikelihood_le_two a₀ a₁ (s k))
    _ = _ := by simp

/-- A uniform bound on event probability differences for two seed block laws. -/
theorem copyBlockMeasure_eventGap_le {N m : ℕ} (a₀ a₁ : CopyParameter)
    {E : Set (Fin m → CopySeed N)} (hE : MeasurableSet E) :
    |(copyBlockMeasure N m a₁).real E - (copyBlockMeasure N m a₀).real E| ≤
      Real.sqrt ((1 + (copyProbability a₁ - copyProbability a₀)^2 /
        (copyProbability a₀ * (1 - copyProbability a₀)))^m - 1) := by
  let μ := copyBlockMeasure N m a₀
  let ν := copyBlockMeasure N m a₁
  let f := copyBlockLikelihood (N := N) (m := m) a₀ a₁
  let g : (Fin m → CopySeed N) → ℝ := fun s => f s - 1
  have hf : Measurable f := measurable_of_countable _
  have hfbound (s : Fin m → CopySeed N) : ‖f s‖ ≤ (2 : ℝ)^m := by
    rw [Real.norm_eq_abs, abs_of_nonneg (copyBlockLikelihood_nonneg a₀ a₁ s)]
    exact copyBlockLikelihood_le a₀ a₁ s
  have hgbound (s : Fin m → CopySeed N) : ‖g s‖ ≤ (2 : ℝ)^m + 1 := by
    exact (norm_sub_le (f s) 1).trans (by simpa using hfbound s)
  have hfi : Integrable f μ := (integrable_const _).mono' hf.aestronglyMeasurable (.of_forall hfbound)
  have hgi : MemLp g 2 μ := MemLp.of_bound ((hf.sub_const 1).aestronglyMeasurable) _ (.of_forall hgbound)
  have hsq : Integrable (fun s => (f s)^2) μ := by
    apply (integrable_const (((2 : ℝ)^m)^2)).mono' (hf.pow_const 2).aestronglyMeasurable
    exact .of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := hfbound s
      rw [Real.norm_eq_abs, abs_of_nonneg (copyBlockLikelihood_nonneg a₀ a₁ s)] at h
      exact pow_le_pow_left₀ (copyBlockLikelihood_nonneg a₀ a₁ s) h 2
  have hd {S : Set (Fin m → CopySeed N)} (hS : MeasurableSet S) :
      ν.real S = ∫ s in S, f s ∂μ := by
    have hν : μ.withDensity (fun s => ENNReal.ofReal (f s)) = ν := copyBlockMeasure_withDensity a₀ a₁
    rw [← hν, withDensity_real_apply_eq_integral hf.ennreal_ofReal.aemeasurable
      (.of_forall fun _ _ => ENNReal.ofReal_lt_top) hS.nullMeasurableSet]
    exact integral_congr_ae (.of_forall fun s =>
      ENNReal.toReal_ofReal (copyBlockLikelihood_nonneg a₀ a₁ s))
  have hmean : ∫ s, f s ∂μ = 1 := by simpa using (hd MeasurableSet.univ).symm
  have hdiff : ν.real E - μ.real E = ∫ s in E, g s ∂μ := by
    calc
      _ = (∫ s in E, f s ∂μ) - ∫ s in E, (1 : ℝ) ∂μ := by
        rw [hd hE, setIntegral_const, smul_eq_mul, mul_one]
      _ = _ := (integral_sub hfi.integrableOn (integrable_const (1 : ℝ)).integrableOn).symm
  have hsecond : (∫ s, (g s)^2 ∂μ) = (∫ s, (f s)^2 ∂μ) - 1 := by
    have he : (fun s => (g s)^2) = fun s => ((f s)^2 - 2 * f s) + 1 := by
      funext s
      dsimp [g]
      ring
    rw [he, integral_add (f := fun s => (f s)^2 - 2*f s) (g := fun _ => (1 : ℝ))
      (hsq.sub (hfi.const_mul 2)) (integrable_const _), integral_sub hsq (hfi.const_mul 2),
      integral_const_mul, hmean]
    simp
    ring
  have hCS := PoetFormal.integral_abs_indicator_le_sqrt hgi hE
  rw [integral_indicator hE, hsecond, copyBlockLikelihood_secondMoment] at hCS
  calc
    _ = |∫ s in E, g s ∂μ| := congrArg abs hdiff
    _ ≤ ∫ s in E, |g s| ∂μ := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ.restrict E) g)
    _ ≤ _ := hCS.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (by have h := Real.sqrt_le_sqrt (measureReal_le_one (μ := μ) (s := E)); simpa only [Real.sqrt_one] using h))

end

end PoetFormal.DCC
