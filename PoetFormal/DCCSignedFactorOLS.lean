import PoetFormal.DCCFactorExtraction
import PoetFormal.DCCSignKernel
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.InfinitePi

/-! Conditional finite-sample error of the protected residuals when the
observed factor has independent symmetric signs. The noise path is fixed
throughout the averaging and need not be independent across time. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix ENNReal Topology

namespace PoetFormal.DCC

noncomputable section

variable {T : ℕ}

private theorem uniformReset_mono {f g : SignState T → ℝ} (h : ∀ s, f s ≤ g s) :
    uniformReset f ≤ uniformReset g := by
  unfold uniformReset
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (by positivity)

private theorem uniformReset_const_mul (c : ℝ) (f : SignState T → ℝ) :
    uniformReset (fun s => c*f s) = c*uniformReset f := by
  unfold uniformReset
  rw [← Finset.mul_sum]
  ring

private theorem uniformReset_sum {ι : Type*} [Fintype ι] (f : ι → SignState T → ℝ) :
    uniformReset (fun s => ∑ i, f i s) = ∑ i, uniformReset (f i) := by
  unfold uniformReset
  rw [Finset.sum_comm,Finset.sum_div]

def signedFactorAverage (e : Fin T → ℝ) (s : SignState T) : ℝ :=
  (∑ t, signVector s t * e t)/(T : ℝ)

theorem signedFactorAverage_meanSquare (e : Fin T → ℝ) :
    uniformReset (fun s => (signedFactorAverage e s)^2) = (∑ t, (e t)^2)/(T : ℝ)^2 := by
  calc
    _ = ((T : ℝ)^2)⁻¹ * uniformReset (fun s =>
        ∑ i, ∑ j, (e i*e j)*(signVector s i*signVector s j)) := by
      rw [← uniformReset_const_mul]
      apply congrArg uniformReset
      funext s
      unfold signedFactorAverage
      rw [div_pow,div_eq_mul_inv,mul_comm _ (((T : ℝ)^2)⁻¹)]
      congr 1
      rw [pow_two,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [uniformReset_sum]
      simp_rw [uniformReset_sum,uniformReset_const_mul,uniformReset_second]
      simp [Matrix.one_apply,mul_ite,← pow_two,div_eq_mul_inv,mul_comm]

/-- Conditional on any bounded noise path, the OLS coefficient error
has a tail bound of order 1/T at every fixed threshold. -/
theorem signedFactorAverage_tail (hT : 0 < T) (e : Fin T → ℝ) {M δ : ℝ}
    (he : ∀ t, |e t| ≤ M) (hδ : 0 < δ) :
    uniformReset (fun s => if δ ≤ |signedFactorAverage e s| then (1 : ℝ) else 0) ≤
      M^2/((T : ℝ)*δ^2) := by
  let hit (s : SignState T) : ℝ := if δ ≤ |signedFactorAverage e s| then 1 else 0
  have hTp : 0 < (T : ℝ) := by exact_mod_cast hT
  have hP : 0 < δ^2 := sq_pos_of_pos hδ
  have hDom (s : SignState T) : δ^2*hit s ≤ (signedFactorAverage e s)^2 := by
    unfold hit
    split
    · rw [mul_one,← sq_abs (signedFactorAverage e s)]
      exact pow_le_pow_left₀ hδ.le ‹δ ≤ |signedFactorAverage e s|› 2
    · rw [mul_zero]
      exact sq_nonneg _
  have hMean := uniformReset_mono hDom
  rw [uniformReset_const_mul,signedFactorAverage_meanSquare] at hMean
  have hSum : (∑ t, (e t)^2) ≤ (T : ℝ)*M^2 := by
    calc
      _ ≤ ∑ _ : Fin T, M^2 := Finset.sum_le_sum fun t _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (e t)) (he t) 2
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hSecond : (∑ t, (e t)^2)/(T : ℝ)^2 ≤ M^2/(T : ℝ) := by
    refine (div_le_div_of_nonneg_right hSum (by positivity)).trans_eq ?_
    field_simp [hTp.ne']
  change uniformReset hit ≤ _
  rw [← div_div]
  exact (le_div_iff₀ hP).2 (by simpa only [mul_comm] using hMean.trans hSecond)

private theorem signVector_abs_eq_one (s : SignState T) (t : Fin T) :
    |signVector s t| = 1 := by
  cases ht : s t <;> norm_num [signVector,ht]

private theorem signVector_score_normalized (s : SignState T) :
    rankOneScoreNormalized (signVector s) := by
  simp [rankOneScoreNormalized,signVector_sq]

private theorem signedProtectedResidual_abs_eq (hT : 0 < T) {N : ℕ}
    (Y : Matrix (Fin T) (Fin N) ℝ) (s : SignState T) (i : Fin N) (a : ℝ) (e : Fin T → ℝ)
    (hY : ∀ t, Y t i = signVector s t*a+e t)
    {M η : ℝ} (hM : 0 ≤ M) (he : ∀ t, |e t| ≤ M) (hη : (T : ℝ)*M ≤ η)
    {b : Fin N → ℝ} {f : Fin T → ℝ}
    (hMin : IsRankOneSofarMin (scalarFactorOLSResidual Y (signVector s)) η b f) (t : Fin T) :
    |scalarFactorOLSResidual Y (signVector s) t i-f t*b i-e t| = |signedFactorAverage e s| := by
  have h := (rankOneSofar_ols_residual_protected hT Y (signVector s) e
    (signVector_score_normalized s) i a hY hM he hη hMin).2 t
  rw [h]
  change |e t-signVector s t*signedFactorAverage e s-e t| = _
  rw [show ∀ u v : ℝ, u-v-u = -v from fun u v => by ring,abs_neg,abs_mul,
    signVector_abs_eq_one,one_mul]

/-- For the actual OLS–SOFAR residual on the two selected coordinates,
the probability that any sampled period exceeds the error threshold
is at most the sum of the two OLS tail bounds. The sample and a global
optimizer may both depend on the realized signs. -/
theorem signedProtectedResidual_tail (hT : 0 < T) {N : ℕ}
    (Y : SignState T → Matrix (Fin T) (Fin N) ℝ) (select : Fin 2 → Fin N)
    (a : Fin 2 → ℝ) (e : Fin 2 → Fin T → ℝ)
    (hY : ∀ s i t, Y s t (select i) = signVector s t*a i+e i t)
    {M η δ : ℝ} (hM : 0 ≤ M) (he : ∀ i t, |e i t| ≤ M) (hη : (T : ℝ)*M ≤ η) (hδ : 0 < δ)
    (b : SignState T → Fin N → ℝ) (f : SignState T → Fin T → ℝ)
    (hMin : ∀ s, IsRankOneSofarMin (scalarFactorOLSResidual (Y s) (signVector s)) η (b s) (f s)) :
    uniformReset (fun s => if ∃ (i : Fin 2) (t : Fin T), δ ≤
      |scalarFactorOLSResidual (Y s) (signVector s) t (select i)-f s t*b s (select i)-e i t|
      then (1 : ℝ) else 0) ≤ 2*M^2/((T : ℝ)*δ^2) := by
  classical
  let hit (i : Fin 2) (s : SignState T) : ℝ := if δ ≤ |signedFactorAverage (e i) s| then 1 else 0
  have hErr (s : SignState T) (i : Fin 2) (t : Fin T) :
      |scalarFactorOLSResidual (Y s) (signVector s) t (select i)-f s t*b s (select i)-e i t| =
      |signedFactorAverage (e i) s| :=
    signedProtectedResidual_abs_eq hT (Y s) s (select i) (a i) (e i)
      (hY s i) hM (he i) hη (hMin s) t
  have hDom (s : SignState T) :
      (if ∃ (i : Fin 2) (t : Fin T), δ ≤
        |scalarFactorOLSResidual (Y s) (signVector s) t (select i)-f s t*b s (select i)-e i t|
        then (1 : ℝ) else 0) ≤ ∑ i, hit i s := by
    have hp (i : Fin 2) : 0 ≤ hit i s := by unfold hit; split <;> norm_num
    split
    · obtain ⟨i,t,h⟩ := ‹∃ (i : Fin 2) (t : Fin T), δ ≤
          |scalarFactorOLSResidual (Y s) (signVector s) t (select i)-f s t*b s (select i)-e i t|›
      rw [hErr s i t] at h
      have hi : hit i s = 1 := ite_eq_left h
      rw [← hi]
      exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun i _ => hp i
  refine (uniformReset_mono hDom).trans ?_
  rw [uniformReset_sum,Fin.sum_univ_two]
  have h0 := signedFactorAverage_tail hT (e 0) (he 0) hδ
  have h1 := signedFactorAverage_tail hT (e 1) (he 1) hδ
  exact (add_le_add h0 h1).trans_eq (by ring)

private theorem uniformSign_measureReal_eq (A : Set (SignState T)) :
    (uniformOn (Set.univ : Set (SignState T))).real A = uniformReset (A.indicator (fun _ => 1)) := by
  classical
  let μ := uniformOn (Set.univ : Set (SignState T))
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  calc
    μ.real A = ∫ s in A, (1 : ℝ) ∂μ := by simp
    _ = ∫ s, A.indicator (fun _ => (1 : ℝ)) s ∂μ := (integral_indicator hA).symm
    _ = _ := by
      simp [μ,uniformOn,ProbabilityTheory.cond,integral_smul_measure,integral_count,uniformReset,
        div_eq_inv_mul]

set_option maxHeartbeats 700000 in
/-- The conditional tail bound integrates over any law of the noise
path. The observed sign vector is independent of this whole path.
No measurable tie-breaking assumption on the joint SOFAR optimizer
is required because the error event equals the OLS score event. -/
theorem signedProtectedResidual_tail_product (hT : 0 < T) {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → SignState T → Matrix (Fin T) (Fin N) ℝ) (select : Fin 2 → Fin N)
    (a : Fin 2 → ℝ) (e : Ω → Fin 2 → Fin T → ℝ)
    (hY : ∀ ω s i t, Y ω s t (select i) = signVector s t*a i+e ω i t)
    (heM : ∀ i t, Measurable (fun ω => e ω i t))
    {M η δ : ℝ} (hM : 0 ≤ M) (he : ∀ ω i t, |e ω i t| ≤ M)
    (hη : (T : ℝ)*M ≤ η) (hδ : 0 < δ)
    (b : Ω → SignState T → Fin N → ℝ) (f : Ω → SignState T → Fin T → ℝ)
    (hMin : ∀ ω s, IsRankOneSofarMin (scalarFactorOLSResidual (Y ω s) (signVector s)) η (b ω s) (f ω s)) :
    (μ.prod (uniformOn (Set.univ : Set (SignState T)))).real {w | ∃ (i : Fin 2) (t : Fin T),
      δ ≤ |scalarFactorOLSResidual (Y w.1 w.2) (signVector w.2) t (select i) -
        f w.1 w.2 t*b w.1 w.2 (select i)-e w.1 i t|} ≤ 2*M^2/((T : ℝ)*δ^2) := by
  classical
  let C := 2*M^2/((T : ℝ)*δ^2)
  let ν := uniformOn (Set.univ : Set (SignState T))
  let m (w : Ω × SignState T) (i : Fin 2) := signedFactorAverage (e w.1 i) w.2
  let E := {w : Ω × SignState T | ∃ i : Fin 2, δ ≤ |m w i|}
  let A := {w : Ω × SignState T | ∃ (i : Fin 2) (t : Fin T), δ ≤
    |scalarFactorOLSResidual (Y w.1 w.2) (signVector w.2) t (select i) -
      f w.1 w.2 t*b w.1 w.2 (select i)-e w.1 i t|}
  have hErr (w : Ω × SignState T) (i : Fin 2) (t : Fin T) :
      |scalarFactorOLSResidual (Y w.1 w.2) (signVector w.2) t (select i) -
        f w.1 w.2 t*b w.1 w.2 (select i)-e w.1 i t| = |m w i| :=
    signedProtectedResidual_abs_eq hT (Y w.1 w.2) w.2 (select i) (a i) (e w.1 i)
      (hY w.1 w.2 i) hM (he w.1 i) hη (hMin w.1 w.2) t
  have hAE : A = E := by
    ext w
    constructor
    · rintro ⟨i,t,h⟩
      exact ⟨i, by simpa only [hErr w i t] using h⟩
    · rintro ⟨i,h⟩
      let t : Fin T := ⟨0,hT⟩
      exact ⟨i,t,by rwa [hErr w i t]⟩
  have hm (i : Fin 2) : Measurable (fun w => m w i) := by
    unfold m signedFactorAverage
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun t _ =>
      ((measurable_of_countable (fun s : SignState T => signVector s t)).comp measurable_snd).mul
        ((heM i t).comp measurable_fst)
  have hE : MeasurableSet E := by
    have hUnion : E = ⋃ i : Fin 2, {w | δ ≤ |m w i|} := by
      ext w
      simp [E]
    rw [hUnion]
    exact MeasurableSet.iUnion (fun i => measurableSet_le measurable_const (continuous_abs.measurable.comp (hm i)))
  have hSlice (ω : Ω) : ν.real ((Prod.mk ω) ⁻¹' E) ≤ C := by
    rw [show ν = uniformOn (Set.univ : Set (SignState T)) from rfl,uniformSign_measureReal_eq]
    have hIndicator : ((Prod.mk ω) ⁻¹' E).indicator (fun _ => (1 : ℝ)) =
        (fun s => if ∃ (i : Fin 2) (t : Fin T), δ ≤
          |scalarFactorOLSResidual (Y ω s) (signVector s) t (select i) -
            f ω s t*b ω s (select i)-e ω i t| then (1 : ℝ) else 0) := by
      funext s
      have hEq : s ∈ (Prod.mk ω) ⁻¹' E ↔ (ω,s) ∈ A := by rw [hAE]; rfl
      by_cases h : s ∈ (Prod.mk ω) ⁻¹' E
      · have hA := hEq.mp h
        simp only [A,Set.mem_ofPred_eq] at hA
        simp [Set.indicator,h,hA]
      · have hA := fun ha => h (hEq.mpr ha)
        change ¬ (∃ (i : Fin 2) (t : Fin T), δ ≤
          |scalarFactorOLSResidual (Y ω s) (signVector s) t (select i) -
            f ω s t*b ω s (select i)-e ω i t|) at hA
        simp [Set.indicator,h,hA]
    rw [hIndicator]
    exact signedProtectedResidual_tail hT (Y ω) select a (e ω) (hY ω) hM (he ω) hη hδ
      (b ω) (f ω) (hMin ω)
  have hMeasure : (μ.prod ν) E ≤ ENNReal.ofReal C := by
    rw [Measure.prod_apply hE]
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal C ∂μ := lintegral_mono fun ω => by
        have h := ENNReal.ofReal_le_ofReal (hSlice ω)
        rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
        exact h
      _ = _ := by simp
  have hC : 0 ≤ C := by unfold C; positivity
  change (μ.prod ν).real A ≤ C
  rw [hAE,measureReal_def,← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hMeasure

def observedSignPathLaw : Measure (ℤ → Bool) :=
  Measure.infinitePi (fun _ : ℤ => uniformOn (Set.univ : Set Bool))

instance : IsProbabilityMeasure observedSignPathLaw := by
  unfold observedSignPathLaw
  infer_instance

def observedSignSample (T : ℕ) (s : ℤ → Bool) : SignState T :=
  fun k => s ((k.val : ℤ)+1)

theorem observedSignSample_measurable (T : ℕ) : Measurable (observedSignSample T) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply ((k.val : ℤ)+1)

/-- All sample sizes can use the same observed sign process. -/
theorem observedSignSample_law (T : ℕ) :
    observedSignPathLaw.map (observedSignSample T) = uniformOn (Set.univ : Set (SignState T)) := by
  have hinj : Function.Injective (fun k : Fin T => (k.val : ℤ)+1) := by
    intro i j h
    apply Fin.ext
    dsimp only at h
    omega
  change (Measure.infinitePi fun _ : ℤ => uniformOn (Set.univ : Set Bool)).map
    (fun (s : ℤ → Bool) (k : Fin T) => s ((k.val : ℤ)+1)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj hinj,Measure.infinitePi_eq_pi]
  have h := uniformOn_pi (f := fun _ : Fin T => (Set.univ : Set Bool))
  have he : Set.univ.pi (fun _ : Fin T => (Set.univ : Set Bool)) = Set.univ := by ext s; simp
  rw [he] at h
  exact h.symm

set_option maxHeartbeats 700000 in
/-- The two-coordinate residual error bound under a single, infinite
observed factor law, with an arbitrary independent noise process. -/
theorem signedProtectedResidual_tail_observed_process (hT : 0 < T) {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → SignState T → Matrix (Fin T) (Fin N) ℝ) (select : Fin 2 → Fin N)
    (a : Fin 2 → ℝ) (e : Ω → Fin 2 → Fin T → ℝ)
    (hY : ∀ ω s i t, Y ω s t (select i) = signVector s t*a i+e ω i t)
    (heM : ∀ i t, Measurable (fun ω => e ω i t))
    {M η δ : ℝ} (hM : 0 ≤ M) (he : ∀ ω i t, |e ω i t| ≤ M)
    (hη : (T : ℝ)*M ≤ η) (hδ : 0 < δ)
    (b : Ω → SignState T → Fin N → ℝ) (f : Ω → SignState T → Fin T → ℝ)
    (hMin : ∀ ω s, IsRankOneSofarMin (scalarFactorOLSResidual (Y ω s) (signVector s)) η (b ω s) (f ω s)) :
    (μ.prod observedSignPathLaw).real {w |
      let s := observedSignSample T w.2
      ∃ (i : Fin 2) (t : Fin T), δ ≤ |scalarFactorOLSResidual (Y w.1 s) (signVector s) t (select i) -
        f w.1 s t*b w.1 s (select i)-e w.1 i t|} ≤ 2*M^2/((T : ℝ)*δ^2) := by
  let G : Ω × (ℤ → Bool) → Ω × SignState T := Prod.map id (observedSignSample T)
  let ν := uniformOn (Set.univ : Set (SignState T))
  let A : Set (Ω × SignState T) := {w | ∃ (i : Fin 2) (t : Fin T), δ ≤
    |scalarFactorOLSResidual (Y w.1 w.2) (signVector w.2) t (select i) -
      f w.1 w.2 t*b w.1 w.2 (select i)-e w.1 i t|}
  have hMap : (μ.prod observedSignPathLaw).map G = μ.prod ν := by
    rw [show G = Prod.map id (observedSignSample T) from rfl,
      ← Measure.map_prod_map μ observedSignPathLaw measurable_id (observedSignSample_measurable T),
      Measure.map_id,observedSignSample_law]
  have hG : Measurable G := measurable_id.prodMap (observedSignSample_measurable T)
  have h := Measure.le_map_apply (μ := μ.prod observedSignPathLaw) hG.aemeasurable A
  rw [hMap] at h
  have h' : (μ.prod observedSignPathLaw).real (G ⁻¹' A) ≤ (μ.prod ν).real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) h
  change (μ.prod observedSignPathLaw).real (G ⁻¹' A) ≤ _
  exact h'.trans (signedProtectedResidual_tail_product hT μ Y select a e hY heM hM he hη hδ b f hMin)

set_option maxHeartbeats 800000 in
/-- The normalized sample-size sequence of actual OLS–SOFAR residuals
satisfies the same maximum-error hypothesis as the residual refit theorem.
This statement uses a fixed probability space for the whole sequence. -/
theorem signedProtectedResidual_extraction_condition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ → ℕ) (select : ∀ n, Fin 2 → Fin (N n))
    (Y : ∀ n, Ω → SignState n → Matrix (Fin n) (Fin (N n)) ℝ) (a : Fin 2 → ℝ)
    (e : ∀ n, Ω → Fin 2 → Fin n → ℝ)
    (hY : ∀ n ω s i t, Y n ω s t (select n i) = signVector s t*a i+e n ω i t)
    (heM : ∀ n i t, Measurable (fun ω => e n ω i t))
    {M : ℝ} (hM : 0 ≤ M) (he : ∀ n ω i t, |e n ω i t| ≤ M)
    (η : ℕ → ℝ) (hη : ∀ n : ℕ, (n : ℝ)*M ≤ η n)
    (b : ∀ n, Ω → SignState n → Fin (N n) → ℝ) (f : ∀ n, Ω → SignState n → Fin n → ℝ)
    (hMin : ∀ n ω s, IsRankOneSofarMin (scalarFactorOLSResidual (Y n ω s) (signVector s))
      (η n) (b n ω s) (f n ω s)) :
    ∃ ε : ℕ → Ω × (ℤ → Bool) → ℝ,
      (∀ n w, 0 ≤ ε n w) ∧
      (∀ n w (i : Fin 2) (t : Fin n),
        let s := observedSignSample n w.2
        |scalarFactorOLSResidual (Y n w.1 s) (signVector s) t (select n i) -
          f n w.1 s t*b n w.1 s (select n i)-e n w.1 i t| ≤ ε n w) ∧
      TendstoInMeasure (μ.prod observedSignPathLaw) ε atTop (fun _ => 0) := by
  let m (n : ℕ) (w : Ω × (ℤ → Bool)) (i : Fin 2) :=
    |signedFactorAverage (e n w.1 i) (observedSignSample n w.2)|
  let ε (n : ℕ) (w : Ω × (ℤ → Bool)) := max (m n w 0) (m n w 1)
  have hε (n : ℕ) (w : Ω × (ℤ → Bool)) : 0 ≤ ε n w := (abs_nonneg _).trans (le_max_left _ _)
  have hErr (n : ℕ) (w : Ω × (ℤ → Bool)) (i : Fin 2) (t : Fin n) :
      let s := observedSignSample n w.2
      |scalarFactorOLSResidual (Y n w.1 s) (signVector s) t (select n i) -
        f n w.1 s t*b n w.1 s (select n i)-e n w.1 i t| = m n w i :=
    signedProtectedResidual_abs_eq ((Nat.zero_le t.val).trans_lt t.isLt)
      (Y n w.1 (observedSignSample n w.2)) (observedSignSample n w.2) (select n i) (a i)
      (e n w.1 i) (hY n w.1 _ i) hM (he n w.1 i) (hη n) (hMin n w.1 _) t
  refine ⟨ε,hε,?_,?_⟩
  · intro n w i t
    dsimp only
    rw [hErr n w i t]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine tendstoInMeasure_iff_measureReal_norm.mpr fun δ hδ => ?_
    have hRate : Tendsto (fun n : ℕ => 2*M^2/((n : ℝ)*δ^2)) atTop (𝓝 0) := by
      simpa only [div_div,zero_div] using (tendsto_const_div_atTop_nhds_zero_nat (2*M^2)).div_const (δ^2)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hRate
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (signedProtectedResidual_tail_observed_process hn μ (Y n) (select n) a (e n) (hY n)
        (heM n) hM (he n) (hη n) hδ (b n) (f n) (hMin n))
    intro w hw
    change δ ≤ |ε n w-0| at hw
    rw [sub_zero,abs_of_nonneg (hε n w)] at hw
    rcases le_max_iff.mp hw with h | h
    · refine ⟨0,⟨0,hn⟩,?_⟩
      simpa only [hErr n w 0 ⟨0,hn⟩] using h
    · refine ⟨1,⟨0,hn⟩,?_⟩
      simpa only [hErr n w 1 ⟨0,hn⟩] using h

end
end PoetFormal.DCC
