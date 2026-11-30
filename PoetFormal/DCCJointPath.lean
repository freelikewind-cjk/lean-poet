import PoetFormal.DCCJointStationary
import PoetFormal.DCCBiasPairLaw
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! The full DCC model on a probability space of trajectories. -/

open MeasureTheory ProbabilityTheory Filter Preorder
open scoped ENNReal Matrix BoundedContinuousFunction BigOperators Topology

namespace PoetFormal.DCC

noncomputable section

private abbrev History (X : Type*) (n : ℕ) := Finset.Iic n → X

def historyLast {X : Type*} {n : ℕ} (h : History X n) : X :=
  h ⟨n, Finset.mem_Iic.mpr le_rfl⟩

private theorem historyLast_measurable {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (historyLast (X := X) (n := n)) :=
  measurable_pi_apply _

private def historyKernel {X : Type*} [MeasurableSpace X] (κ : Kernel X X) (n : ℕ) :
    Kernel (History X n) X :=
  κ.comap historyLast (historyLast_measurable n)

private instance {X : Type*} [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (historyKernel κ n) := Kernel.IsMarkovKernel.comap _ _

private def statePathLaw {X : Type*} [MeasurableSpace X] (κ : Kernel X X)
    [IsMarkovKernel κ] (μ : Measure X) : Measure (ℕ → X) :=
  Kernel.trajMeasure (X := fun _ => X) μ (historyKernel κ)

private instance {X : Type*} [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ]
    (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (statePathLaw κ μ) := by
  unfold statePathLaw
  infer_instance

private theorem statePathLaw_history_next {X : Type*} [MeasurableSpace X] (κ : Kernel X X)
    [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    (statePathLaw κ μ).map (frestrictLe n) ⊗ₘ historyKernel κ n =
      (statePathLaw κ μ).map (fun x => (frestrictLe n x, x (n+1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

private theorem statePathLaw_initial {X : Type*} [MeasurableSpace X] (κ : Kernel X X)
    [IsMarkovKernel κ] (μ : Measure X) : (statePathLaw κ μ).map (fun x => x 0) = μ := by
  let e : History X 0 ≃ᵐ X := MeasurableEquiv.piUnique _
  have he : (fun x : ℕ → X => x 0) = e ∘ frestrictLe 0 := rfl
  rw [he, ← Measure.map_map e.measurable (measurable_frestrictLe _), statePathLaw,
    Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  exact e.symm.map_symm_map

private theorem compProd_map_history {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ] (κ : Kernel Y Z) [IsSFiniteKernel κ]
    (f : X → Y) (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f (id : Z → Z)) = μ.map f ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    Measure.compProd_apply (hs.preimage (hf.prodMap measurable_id)), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

private def dropHistory {X : Type*} (n : ℕ) (h : History X (n+1)) : History X n :=
  fun i => h ⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp i.2))⟩

private theorem dropHistory_measurable {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (dropHistory (X := X) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private def appendHistory {X : Type*} (n : ℕ) (p : History X n × X) : History X (n+1) :=
  fun i => if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2

private theorem appendHistory_measurable {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (appendHistory (X := X) n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i.1 ≤ n
  · simpa only [appendHistory, dite_eq_left h, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : Finset.Iic n => X) ⟨i.1, Finset.mem_Iic.mpr h⟩).comp
        (measurable_fst : Measurable (Prod.fst : History X n × X → History X n))
  · simpa only [appendHistory, dite_eq_right h] using
      (measurable_snd : Measurable (Prod.snd : History X n × X → X))

private theorem appendHistory_prefix {X : Type*} (x : ℕ → X) (n : ℕ) :
    appendHistory n (frestrictLe n x, x (n+1)) = frestrictLe (n+1) x := by
  funext i
  by_cases h : i.1 ≤ n
  · simp [appendHistory, h, frestrictLe_apply]
  · have hi := Finset.mem_Iic.mp i.2
    simp only [appendHistory, dite_eq_right h, frestrictLe_apply]
    congr 1
    omega

private def pathShift {X : Type*} (x : ℕ → X) (n : ℕ) : X := x (n+1)

private theorem pathShift_measurable {X : Type*} [MeasurableSpace X] :
    Measurable (pathShift (X := X)) := Measurable.of_eval fun _ => measurable_pi_apply _

theorem map_frestrictLe_eq_imp_eq {X : Type*} [MeasurableSpace X]
    (P Q : Measure (ℕ → X)) [IsFiniteMeasure P]
    (h : ∀ n, P.map (frestrictLe n) = Q.map (frestrictLe n)) : P = Q := by
  let ν (n : ℕ) := P.map (frestrictLe n)
  have hν : IsProjectiveMeasureFamily (α := fun _ : ℕ => X) (inducedFamily (X := fun _ => X) ν) := by
    apply isProjectiveMeasureFamily_inducedFamily
    intro a b hab
    rw [show ν b = P.map (frestrictLe b) from rfl,
      Measure.map_map (measurable_frestrictLe₂ hab) (measurable_frestrictLe b)]
    rfl
  have hP : IsProjectiveLimit P (inducedFamily (X := fun _ => X) ν) := by
    apply (isProjectiveLimit_nat_iff hν P).2
    intro n
    rw [inducedFamily_Iic]
  have hQ : IsProjectiveLimit Q (inducedFamily (X := fun _ => X) ν) := by
    apply (isProjectiveLimit_nat_iff hν Q).2
    intro n
    rw [inducedFamily_Iic, ← h n]
  have hfinite (I : Finset ℕ) : IsFiniteMeasure (inducedFamily (X := fun _ => X) ν I) := by
    unfold inducedFamily
    change IsFiniteMeasure ((P.map (frestrictLe (I.sup id))).map _)
    infer_instance
  exact @IsProjectiveLimit.unique ℕ (fun _ => X) _ _ P Q hfinite hP hQ

private theorem statePathLaw_shift {X : Type*} [MeasurableSpace X] (κ : Kernel X X)
    [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ] (hμ : κ ∘ₘ μ = μ) :
    (statePathLaw κ μ).map pathShift = statePathLaw κ μ := by
  let P := statePathLaw κ μ
  let P' := P.map pathShift
  let : IsProbabilityMeasure P' := inferInstanceAs (IsProbabilityMeasure (P.map pathShift))
  change P' = P
  apply map_frestrictLe_eq_imp_eq
  intro n
  induction n with
  | zero =>
    have hnext := congrArg Measure.snd (statePathLaw_history_next κ μ 0)
    rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hnext
    change historyKernel κ 0 ∘ₘ P.map (frestrictLe 0) = P.map (fun x => x 1) at hnext
    have hlast : historyKernel κ 0 ∘ₘ P.map (frestrictLe 0) = κ ∘ₘ P.map (fun x => x 0) := by
      rw [Measure.bind_map (measurable_frestrictLe _).aemeasurable (historyKernel κ 0).aemeasurable,
        Measure.bind_map (measurable_pi_apply 0).aemeasurable κ.aemeasurable]
      rfl
    rw [hlast, statePathLaw_initial, hμ] at hnext
    have h0 : P'.map (fun x => x 0) = P.map (fun x => x 0) := by
      rw [show P' = P.map pathShift from rfl, Measure.map_map (by fun_prop) pathShift_measurable]
      exact hnext.symm.trans (statePathLaw_initial κ μ).symm
    let e : History X 0 ≃ᵐ X := MeasurableEquiv.piUnique _
    apply e.map_measurableEquiv_injective
    rw [Measure.map_map e.measurable (by fun_prop), Measure.map_map e.measurable (by fun_prop)]
    exact h0
  | succ n ih =>
    have hd := dropHistory_measurable (X := X) n
    have hnext := congrArg (fun m : Measure (History X (n+1) × X) =>
      m.map (Prod.map (dropHistory n) (id : X → X))) (statePathLaw_history_next κ μ (n+1))
    change ((P.map (frestrictLe (n+1))) ⊗ₘ historyKernel κ (n+1)).map
      (Prod.map (dropHistory n) id) = _ at hnext
    have hk : historyKernel κ (n+1) = (historyKernel κ n).comap (dropHistory n) hd := by
      ext h : 1
      rfl
    rw [hk, compProd_map_history _ _ _ hd, Measure.map_map hd (by fun_prop),
      Measure.map_map (hd.prodMap measurable_id) (by fun_prop)] at hnext
    have hhist : P.map (dropHistory n ∘ frestrictLe (n+1)) = P'.map (frestrictLe n) := by
      rw [show P' = P.map pathShift from rfl, Measure.map_map (by fun_prop) pathShift_measurable]
      rfl
    have hjoint : P'.map (fun x => (frestrictLe n x, x (n+1))) =
        P.map (fun x => (frestrictLe n x, x (n+1))) := by
      rw [show P' = P.map pathShift from rfl, Measure.map_map (by fun_prop) pathShift_measurable]
      rw [hhist, ih, statePathLaw_history_next] at hnext
      exact hnext.symm
    have ha := appendHistory_measurable (X := X) n
    have happ := congrArg (fun m : Measure (History X n × X) => m.map (appendHistory n)) hjoint
    rw [Measure.map_map ha (by fun_prop), Measure.map_map ha (by fun_prop)] at happ
    have he : appendHistory n ∘ (fun x : ℕ → X => (frestrictLe n x, x (n+1))) =
        frestrictLe (n+1) := funext fun x => appendHistory_prefix x n
    rwa [he] at happ

/-- The stationary initial law obtained by averaging coordinate reflections
of an invariant law of the same DCC transition. -/
def fullBiasInitialLaw (d : ℕ) : ProbabilityMeasure (FullBiasCompactState d) :=
  fullBiasReflectAverage (fullBiasCompactKernel_exists_invariant d).choose

theorem fullBiasInitialLaw_invariant (d : ℕ) :
    fullBiasCompactKernel d ∘ₘ (fullBiasInitialLaw d : Measure _) = fullBiasInitialLaw d :=
  fullBiasReflectAverage_invariant _ (fullBiasCompactKernel_exists_invariant d).choose_spec

/-- One-sided observations of the full model from its stationary initial law. -/
def fullBiasPathLaw (d : ℕ) : Measure (ℕ → FullBiasCompactState d) :=
  statePathLaw (fullBiasCompactKernel d) (fullBiasInitialLaw d)

instance (d : ℕ) : IsProbabilityMeasure (fullBiasPathLaw d) := by
  unfold fullBiasPathLaw
  infer_instance

/-- Invariance of the entire path law under a time shift gives equality of
all finite-dimensional distributions at shifted times. -/
theorem fullBiasPathLaw_shift (d : ℕ) :
    MeasurePreserving (fun (x : ℕ → FullBiasCompactState d) n => x (n+1))
      (fullBiasPathLaw d) (fullBiasPathLaw d) :=
  ⟨pathShift_measurable, statePathLaw_shift _ _ (fullBiasInitialLaw_invariant d)⟩

theorem fullBiasPathLaw_shiftBy (d k : ℕ) :
    MeasurePreserving (fun (x : ℕ → FullBiasCompactState d) n => x (n+k))
      (fullBiasPathLaw d) (fullBiasPathLaw d) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih => exact ih.comp (fullBiasPathLaw_shift d)

theorem fullBiasPathLaw_marginal (d n : ℕ) :
    (fullBiasPathLaw d).map (fun x => x n) = fullBiasInitialLaw d := by
  have h := fullBiasPathLaw_shiftBy d n
  have he := congrArg (Measure.map (fun x : ℕ → FullBiasCompactState d => x 0)) h.map_eq
  rw [Measure.map_map (measurable_pi_apply 0) h.measurable] at he
  have h0 : (fullBiasPathLaw d).map (fun x => x 0) = fullBiasInitialLaw d :=
    statePathLaw_initial _ _
  change (fullBiasPathLaw d).map (fun x => x (0+n)) = (fullBiasPathLaw d).map (fun x => x 0) at he
  rw [zero_add, h0] at he
  exact he

private theorem fullBiasPathLaw_marginal_integral {d : ℕ} (n : ℕ)
    (g : FullBiasCompactState d → ℝ) (hg : Continuous g) :
    (∫ w, g (w n) ∂fullBiasPathLaw d) = ∫ x, g x ∂(fullBiasInitialLaw d : Measure _) := by
  rw [← integral_map (measurable_pi_apply n).aemeasurable hg.aestronglyMeasurable,
    fullBiasPathLaw_marginal]

/-- The auxiliary population second-moment matrix is the identity. -/
theorem fullBiasPathLaw_aux_second (d n : ℕ) (i j : Fin d) :
    (∫ w, fullBiasCompactShock (w n) (Sum.inr i) * fullBiasCompactShock (w n) (Sum.inr j)
      ∂fullBiasPathLaw d) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [fullBiasPathLaw_marginal_integral n (fun x => fullBiasCompactShock x (Sum.inr i) * fullBiasCompactShock x (Sum.inr j))
    ((fullBiasCompactShock_continuous (Sum.inr i)).mul (fullBiasCompactShock_continuous (Sum.inr j)))]
  by_cases h : i = j
  · subst j
    simp_rw [← pow_two, Matrix.one_apply_eq]
    exact fullBiasKernel_invariant_shock_sq _ (fullBiasInitialLaw_invariant d) _
  · rw [Matrix.one_apply_ne h]
    exact fullBiasReflectAverage_extra_offDiag _ h

theorem fullBiasPathLaw_aux_cross (d n : ℕ) (i : Fin 2) (j : Fin d) :
    (∫ w, fullBiasCompactShock (w n) (Sum.inl i) * fullBiasCompactShock (w n) (Sum.inr j)
      ∂fullBiasPathLaw d) = 0 := by
  rw [fullBiasPathLaw_marginal_integral n (fun x => fullBiasCompactShock x (Sum.inl i) * fullBiasCompactShock x (Sum.inr j))
    ((fullBiasCompactShock_continuous (Sum.inl i)).mul (fullBiasCompactShock_continuous (Sum.inr j)))]
  exact fullBiasReflectAverage_cross_second _ i j

theorem fullBiasPathLaw_shock_mean (d n : ℕ) (i : Fin 2 ⊕ Fin d) :
    (∫ w, fullBiasCompactShock (w n) i ∂fullBiasPathLaw d) = 0 := by
  rw [fullBiasPathLaw_marginal_integral n (fun x => fullBiasCompactShock x i) (fullBiasCompactShock_continuous i)]
  exact fullBiasKernel_invariant_shock_mean _ (fullBiasInitialLaw_invariant d) i

/-- The joint law of any finite collection of standardized shocks is
invariant under a common time shift. -/
theorem fullBiasPathLaw_shock_block_shift {d m : ℕ} (t : Fin m → ℕ) (k : ℕ) :
    (fullBiasPathLaw d).map (fun x j => fullBiasCompactShock (x (t j+k))) =
      (fullBiasPathLaw d).map (fun x j => fullBiasCompactShock (x (t j))) := by
  let S (x : ℕ → FullBiasCompactState d) (n : ℕ) := x (n+k)
  have hS : MeasurePreserving S (fullBiasPathLaw d) (fullBiasPathLaw d) := fullBiasPathLaw_shiftBy d k
  let G (x : ℕ → FullBiasCompactState d) (j : Fin m) := fullBiasCompactShock (x (t j))
  have hG : Measurable G := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (fullBiasCompactShock_continuous i).measurable.comp (measurable_pi_apply (t j))
  change (fullBiasPathLaw d).map (G ∘ S) = (fullBiasPathLaw d).map G
  rw [← Measure.map_map hG hS.measurable, hS.map_eq]

/-- Information given by all model states from time zero through time `n`. -/
abbrev fullBiasHistorySigma (d n : ℕ) : MeasurableSpace (ℕ → FullBiasCompactState d) :=
  MeasurableSpace.comap (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n)
    inferInstance

theorem fullBiasHistorySigma_le (d n : ℕ) :
    fullBiasHistorySigma d n ≤ (inferInstance : MeasurableSpace (ℕ → FullBiasCompactState d)) :=
  (measurable_frestrictLe n : Measurable
    (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n)).comap_le

theorem fullBiasHistorySigma_mono {d n m : ℕ} (h : n ≤ m) :
    fullBiasHistorySigma d n ≤ fullBiasHistorySigma d m := by
  have hF : Measurable[fullBiasHistorySigma d m]
      (frestrictLe m : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) m) :=
    Measurable.of_comap_le le_rfl
  let f : History (FullBiasCompactState d) m → History (FullBiasCompactState d) n :=
    frestrictLe₂ (π := fun _ => FullBiasCompactState d) h
  have hf : Measurable f := measurable_frestrictLe₂ (X := fun _ => FullBiasCompactState d) h
  have hC : Measurable[fullBiasHistorySigma d m] (f ∘ frestrictLe m) := hf.comp hF
  change Measurable[fullBiasHistorySigma d m]
    (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n) at hC
  exact hC.comap_le

theorem fullBiasHistorySigma_eval (d n : ℕ) :
    Measurable[fullBiasHistorySigma d n] (fun (x : ℕ → FullBiasCompactState d) => x n) := by
  have hF : Measurable[fullBiasHistorySigma d n]
      (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n) :=
    Measurable.of_comap_le le_rfl
  exact (historyLast_measurable n).comp hF

/-- A lower bound on a state-dependent transition event propagates to
the full trajectory even when the prior event uses the entire prefix. -/
theorem fullBiasPathLaw_step_event_lower {d n : ℕ}
    (A : Set (ℕ → FullBiasCompactState d)) (hA : MeasurableSet[fullBiasHistorySigma d n] A)
    (G : Set (FullBiasCompactState d × FullBiasCompactState d)) (hG : MeasurableSet G)
    (q : ℝ≥0∞)
    (hLower : ∀ w ∈ A, q ≤ fullBiasCompactKernel d (w n) {y | (w n,y) ∈ G}) :
    q * fullBiasPathLaw d A ≤ fullBiasPathLaw d (A ∩ {w | (w n,w (n+1)) ∈ G}) := by
  let P := fullBiasPathLaw d
  let K := fullBiasCompactKernel d
  let hist : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n := frestrictLe n
  let join (w : ℕ → FullBiasCompactState d) := (hist w,w (n+1))
  have hHist : Measurable hist := measurable_frestrictLe n
  have hj : Measurable join := hHist.prodMk (measurable_pi_apply (n+1))
  have hAmb := fullBiasHistorySigma_le d n A hA
  obtain ⟨C,hC,hE⟩ : ∃ C : Set (History (FullBiasCompactState d) n),
      MeasurableSet C ∧ hist ⁻¹' C = A := MeasurableSpace.measurableSet_comap.mp hA
  let L : Set (History (FullBiasCompactState d) n × FullBiasCompactState d) :=
    {p | p.1 ∈ C ∧ (historyLast p.1,p.2) ∈ G}
  have hL : MeasurableSet L := (measurable_fst hC).inter
    (((historyLast_measurable n).comp measurable_fst).prodMk measurable_snd hG)
  have hEvent : A ∩ {w | (w n,w (n+1)) ∈ G} = join ⁻¹' L := by
    rw [← hE]
    rfl
  change q * P A ≤ P (A ∩ {w | (w n,w (n+1)) ∈ G})
  rw [hEvent, ← Measure.map_apply hj hL]
  have hJoint : (P.map hist) ⊗ₘ historyKernel K n = P.map join :=
    statePathLaw_history_next K (fullBiasInitialLaw d) n
  rw [← hJoint, Measure.compProd_apply hL,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hL) hHist,
    ← lintegral_indicator_const hAmb q]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw]
    have hc : hist w ∈ C := by rw [← hE] at hw; exact hw
    have hSlice : Prod.mk (hist w) ⁻¹' L = {y | (w n,y) ∈ G} := by
      ext y
      simp [L,hc,historyLast,hist,frestrictLe_apply]
    change q ≤ K (w n) (Prod.mk (hist w) ⁻¹' L)
    rw [hSlice]
    exact hLower w hw
  · simp [Set.indicator,hw]

/-- The event records one preparatory positive pair update followed by
the specified number of exact updates of the selected auxiliary coordinate. -/
def fullBiasPositiveRunEvent {d : ℕ} (i : Fin d) (start : ℕ) :
    ℕ → Set (ℕ → FullBiasCompactState d)
  | 0 => {w | (w (start+1)).1 = (true,true,false)}
  | len+1 => fullBiasPositiveRunEvent i start len ∩ {w |
      (w (start+1+len), w (start+1+(len+1))) ∈ fullBiasPositiveRunStep i}

private theorem fullBiasPositiveRunEvent_history_measurable {d : ℕ} (i : Fin d) (start len : ℕ) :
    MeasurableSet[fullBiasHistorySigma d (start+1+len)] (fullBiasPositiveRunEvent i start len) := by
  induction len with
  | zero =>
    exact measurableSet_eq_fun (measurable_fst.comp (fullBiasHistorySigma_eval d (start+1))) measurable_const
  | succ len ih =>
    have hm : fullBiasHistorySigma d (start+1+len) ≤ fullBiasHistorySigma d (start+1+(len+1)) :=
      fullBiasHistorySigma_mono (by omega)
    exact (hm _ ih).inter ((fullBiasPositiveRunStep_measurable i).preimage
      (((fullBiasHistorySigma_eval d _).mono hm le_rfl).prodMk (fullBiasHistorySigma_eval d _)))

private theorem fullBiasPositiveRunEvent_value {d : ℕ} (i : Fin d) (start len : ℕ)
    (w : ℕ → FullBiasCompactState d) (h : w ∈ fullBiasPositiveRunEvent i start len) :
    (w (start+1+len)).1 = (true,true,false) ∧
      (w (start+1+len)).2 i = (fullBiasAuxPositiveRunMap^[len]) ((w (start+1)).2 i : ℝ) := by
  induction len with
  | zero =>
    exact ⟨h,rfl⟩
  | succ len ih =>
    obtain ⟨hPast,hStep⟩ := h
    obtain ⟨hPair,hAux⟩ := hStep
    refine ⟨hPair,?_⟩
    rw [Function.iterate_succ_apply', ← (ih hPast).2]
    exact hAux

/-- The run retains its positive lower probability after intersecting
with an arbitrary event determined by the earlier trajectory. -/
theorem fullBiasPositiveRunEvent_probability_inter {d : ℕ} (i : Fin d) (start len : ℕ)
    (A : Set (ℕ → FullBiasCompactState d)) (hA : MeasurableSet[fullBiasHistorySigma d start] A) :
    ENNReal.ofReal (1/8) * (ENNReal.ofReal (1/32))^len * fullBiasPathLaw d A ≤
      fullBiasPathLaw d (A ∩ fullBiasPositiveRunEvent i start len) := by
  induction len with
  | zero =>
    let G : Set (FullBiasCompactState d × FullBiasCompactState d) :=
      {p | p.2.1 = (true,true,false)}
    have hG : MeasurableSet G := measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
    have hh := fullBiasPathLaw_step_event_lower (d := d) (n := start) A hA
      G hG (ENNReal.ofReal (1/8)) (fun w _ => fullBiasCompactKernel_positiveSeed_lower (w start))
    simpa only [pow_zero,mul_one,fullBiasPositiveRunEvent,G,Set.mem_ofPred_eq] using hh
  | succ len ih =>
    let q := ENNReal.ofReal (1/32)
    have hAm := (fullBiasHistorySigma_mono (d := d) (n := start) (m := start+1+len) (by omega)) A hA
    have hh := fullBiasPathLaw_step_event_lower (A ∩ fullBiasPositiveRunEvent i start len)
      (hAm.inter (fullBiasPositiveRunEvent_history_measurable i start len))
      (fullBiasPositiveRunStep i) (fullBiasPositiveRunStep_measurable i)
      q (fun w hw => fullBiasCompactKernel_positiveRunStep_lower _ i
        (fullBiasPositiveRunEvent_value i start len w hw.2).1)
    change ENNReal.ofReal (1/8) * q^(len+1) * fullBiasPathLaw d A ≤ _
    calc
      _ = q * (ENNReal.ofReal (1/8) * q^len * fullBiasPathLaw d A) := by rw [pow_succ]; ac_rfl
      _ ≤ q * fullBiasPathLaw d (A ∩ fullBiasPositiveRunEvent i start len) := by gcongr
      _ ≤ _ := by simpa only [fullBiasPositiveRunEvent, Set.inter_assoc, Nat.add_assoc] using hh

theorem fullBiasPositiveRunEvent_probability {d : ℕ} (i : Fin d) (start len : ℕ) :
    ENNReal.ofReal (1/8) * (ENNReal.ofReal (1/32))^len ≤
      fullBiasPathLaw d (fullBiasPositiveRunEvent i start len) := by
  simpa only [measure_univ,mul_one,Set.univ_inter] using
    fullBiasPositiveRunEvent_probability_inter i start len Set.univ MeasurableSet.univ

theorem fullBiasPositiveRunEvent_subset {d : ℕ} (i : Fin d) (start : ℕ)
    {j len : ℕ} (hj : j ≤ len) :
    fullBiasPositiveRunEvent i start len ⊆ fullBiasPositiveRunEvent i start j := by
  induction len with
  | zero =>
    have he : j = 0 := by omega
    subst j
    exact Set.Subset.rfl
  | succ len ih =>
    rcases (Nat.le_succ_iff_eq_or_le.mp hj) with he | h
    · rw [he]
    · intro w hw
      exact ih h hw.1

/-- On the actual path, the final prescribed block can be made uniformly
close to a positive dimension-independent auxiliary value. The
probability bound also holds relative to an arbitrary earlier event. -/
theorem fullBiasPathLaw_stable_auxiliary_run :
    ∃ xStar ≥ (16/31 : ℝ), xStar ≤ fullBiasStateRadius ∧
      ∀ ε > (0 : ℝ), ∃ burn : ℕ, ∀ (len d : ℕ) (i : Fin d) (start : ℕ)
      (A : Set (ℕ → FullBiasCompactState d)) (_ : MeasurableSet[fullBiasHistorySigma d start] A),
      ENNReal.ofReal (1/8) * (ENNReal.ofReal (1/32))^(burn+len) * fullBiasPathLaw d A ≤
        fullBiasPathLaw d (A ∩ {w | ∀ j ≤ len,
          (w (start+1+burn+j)).1 = (true,true,false) ∧
          |(w (start+1+burn+j)).2 i - xStar| ≤ ε}) := by
  obtain ⟨xStar,hLow,hR,_,hIter⟩ := fullBiasAuxPositiveRun_fixedPoint
  refine ⟨xStar,hLow,hR,?_⟩
  intro ε hε
  have hLim : Tendsto (fun n : ℕ => (15/16 : ℝ)^n*(2*fullBiasStateRadius)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 15/16) (by norm_num)).mul_const (2*fullBiasStateRadius)
  obtain ⟨burn,hBurn⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds hε))
  refine ⟨burn,?_⟩
  intro len d i start A hA
  refine (fullBiasPositiveRunEvent_probability_inter i start (burn+len) A hA).trans (measure_mono ?_)
  intro w hw
  refine ⟨hw.1,?_⟩
  intro j hj
  have hRj : burn+j ≤ burn+len := Nat.add_le_add_left hj burn
  have hVal := fullBiasPositiveRunEvent_value i start (burn+j) w
    (fullBiasPositiveRunEvent_subset i start hRj hw.2)
  rw [← Nat.add_assoc] at hVal
  refine ⟨hVal.1,?_⟩
  rw [hVal.2]
  exact (hIter _ _ (abs_le.mpr ((w (start+1)).2 i).property)).trans
    ((hBurn (burn+j) (Nat.le_add_right burn j)).le)

private theorem fullBiasPathLaw_test_measurable {d : ℕ} (n : ℕ) (g : FullBiasCompactState d →ᵇ ℝ) :
    Measurable (fun (x : ℕ → FullBiasCompactState d) => g (x n)) :=
  (g.continuous.measurable.comp (fullBiasHistorySigma_eval d n)).mono (fullBiasHistorySigma_le d n) le_rfl

private theorem fullBiasPathLaw_integrable {d : ℕ} (n : ℕ) (g : FullBiasCompactState d →ᵇ ℝ) :
    Integrable (fun x => g (x n)) (fullBiasPathLaw d) :=
  Integrable.of_bound (fullBiasPathLaw_test_measurable n g).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun _ => g.norm_coe_le_norm _)

theorem fullBiasPathLaw_condExp {d n : ℕ} (g : FullBiasCompactState d →ᵇ ℝ) :
    (fullBiasPathLaw d)[fun x => g (x (n+1)) | fullBiasHistorySigma d n] =ᵐ[fullBiasPathLaw d]
      fun x => ∫ y, g y ∂fullBiasCompactKernel d (x n) := by
  let P := fullBiasPathLaw d
  let X : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n := frestrictLe n
  let Y : (ℕ → FullBiasCompactState d) → FullBiasCompactState d := fun x => x (n+1)
  have hX : Measurable X := measurable_frestrictLe n
  have hY : Measurable Y := measurable_pi_apply (n+1)
  have hne : Nonempty (FullBiasCompactState d) := ⟨(false, false, false), fun _ =>
    ⟨0, neg_nonpos.mpr fullBiasStateRadius_nonneg, fullBiasStateRadius_nonneg⟩⟩
  have hg : Integrable (fun x => g (Y x)) P :=
    (g.integrable (μ := P.map Y)).comp_measurable hY
  have hcond : condDistrib Y X P =ᵐ[P.map X] historyKernel (fullBiasCompactKernel d) n :=
    Kernel.condDistrib_trajMeasure (X := fun _ => FullBiasCompactState d)
  refine (condExp_ae_eq_integral_condDistrib hX hY.aemeasurable g.continuous.stronglyMeasurable hg).trans ?_
  filter_upwards [ae_of_ae_map hX.aemeasurable hcond] with x hx
  rw [hx]
  rfl

/-- The future conditional mean over `m` transitions given the state
history through `n` is the `m`-fold transition test applied at `n`. -/
theorem fullBiasPathLaw_condExp_iterate {d : ℕ} (n m : ℕ) (g : FullBiasCompactState d →ᵇ ℝ) :
    (fullBiasPathLaw d)[fun x => g (x (n+m)) | fullBiasHistorySigma d n] =ᵐ[fullBiasPathLaw d]
      fun x => fullBiasTestIterate m g (x n) := by
  induction m generalizing g with
  | zero =>
    simp only [Nat.add_zero, fullBiasTestIterate]
    have hg : StronglyMeasurable[fullBiasHistorySigma d n] (fun x => g (x n)) :=
      (g.continuous.measurable.comp (fullBiasHistorySigma_eval d n)).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (fullBiasHistorySigma_le d n)
      hg (fullBiasPathLaw_integrable n g)]
  | succ m ih =>
    have hM := fullBiasHistorySigma_mono (d := d) (Nat.le_add_right n m)
    have hTower := condExp_condExp_of_le (μ := fullBiasPathLaw d)
      (f := fun x => g (x (n+m+1))) hM (fullBiasHistorySigma_le d (n+m))
    change (fullBiasPathLaw d)[fun x => g (x (n+m+1)) | fullBiasHistorySigma d n] =ᵐ[fullBiasPathLaw d]
      fun x => fullBiasTestIterate m (fullBiasStepTest g) (x n)
    exact hTower.symm.trans ((condExp_congr_ae (fullBiasPathLaw_condExp (n := n+m) g)).trans
      (ih (fullBiasStepTest g)))

theorem fullBiasPathLaw_integral_product_iterate {d : ℕ} (n m : ℕ)
    (f g : FullBiasCompactState d →ᵇ ℝ) :
    (∫ x, f (x n)*g (x (n+m)) ∂fullBiasPathLaw d) =
      ∫ x, f (x n)*fullBiasTestIterate m g (x n) ∂fullBiasPathLaw d := by
  let P := fullBiasPathLaw d
  let F (x : ℕ → FullBiasCompactState d) := f (x n)
  let G (x : ℕ → FullBiasCompactState d) := g (x (n+m))
  have hF : StronglyMeasurable[fullBiasHistorySigma d n] F :=
    (f.continuous.measurable.comp (fullBiasHistorySigma_eval d n)).stronglyMeasurable
  have hFG : Integrable (F*G) P := by
    have hm : Measurable (F*G) := (fullBiasPathLaw_test_measurable n f).mul
      (fullBiasPathLaw_test_measurable (n+m) g)
    refine Integrable.of_bound hm.aestronglyMeasurable (‖f‖*‖g‖) (Eventually.of_forall fun x => ?_)
    change ‖f (x n)*g (x (n+m))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  calc
    _ = ∫ x, P[F*G | fullBiasHistorySigma d n] x ∂P := (integral_condExp (fullBiasHistorySigma_le d n)).symm
    _ = ∫ x, F x*P[G | fullBiasHistorySigma d n] x ∂P := integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left hF hFG (fullBiasPathLaw_integrable (n+m) g))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [fullBiasPathLaw_condExp_iterate n m g] with x hx
      rw [hx]

/-- A dimension-free lagged covariance bound for off-diagonal products
that involve at least one auxiliary standardized shock. -/
theorem fullBiasPathLaw_cross_lag_bound {d : ℕ} (n m : ℕ) {i : Fin 2 ⊕ Fin d} {j : Fin d}
    (hij : i ≠ Sum.inr j) :
    |∫ x, fullBiasCrossTest i j (x n)*fullBiasCrossTest i j (x (n+m)) ∂fullBiasPathLaw d| ≤
      fullBiasShockRadius^4*(2/3 : ℝ)^m := by
  rw [fullBiasPathLaw_integral_product_iterate]
  refine abs_integral_le_integral_abs.trans ?_
  have h (x : ℕ → FullBiasCompactState d) :
      |fullBiasCrossTest i j (x n)*fullBiasTestIterate m (fullBiasCrossTest i j) (x n)| ≤
        fullBiasShockRadius^4*(2/3 : ℝ)^m := by
    rw [abs_mul]
    calc
      _ ≤ fullBiasShockRadius^2*(fullBiasShockRadius*fullBiasStateRadius*(2/3 : ℝ)^m) :=
        mul_le_mul (fullBiasCrossTest_abs_le i j _) (fullBiasTestIterate_cross_bound m hij _)
          (abs_nonneg _) (sq_nonneg _)
      _ ≤ _ := by
        have hR : fullBiasStateRadius ≤ fullBiasShockRadius := by
          unfold fullBiasShockRadius
          linarith
        calc
          _ ≤ fullBiasShockRadius^2*(fullBiasShockRadius*fullBiasShockRadius*(2/3 : ℝ)^m) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hR fullBiasShockRadius_nonneg) (by positivity)) (sq_nonneg _)
          _ = _ := by ring
  let F (x : ℕ → FullBiasCompactState d) :=
    |fullBiasCrossTest i j (x n)*fullBiasTestIterate m (fullBiasCrossTest i j) (x n)|
  have hm : Measurable F := (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp
    ((fullBiasPathLaw_test_measurable n (fullBiasCrossTest i j)).mul
      (fullBiasPathLaw_test_measurable n (fullBiasTestIterate m (fullBiasCrossTest i j))))
  have hB : ∀ᵐ x ∂fullBiasPathLaw d, ‖F x‖ ≤ fullBiasShockRadius^4*(2/3 : ℝ)^m :=
    Eventually.of_forall fun x => by simpa only [F, Real.norm_eq_abs, abs_abs] using h x
  have hi := Integrable.of_bound hm.aestronglyMeasurable _ hB
  have hI := integral_mono hi (integrable_const _) h
  simpa only [integral_const, probReal_univ, one_smul] using hI

/-- Each next standardized innovation has conditional mean zero on the
trajectory probability space, given the entire available history. -/
theorem fullBiasPathLaw_condExp_shock {d n : ℕ} (i : Fin 2 ⊕ Fin d) :
    (fullBiasPathLaw d)[fun x => fullBiasCompactShock (x (n+1)) i | fullBiasHistorySigma d n]
      =ᵐ[fullBiasPathLaw d] 0 := by
  let g := BoundedContinuousFunction.mkOfCompact ⟨_, fullBiasCompactShock_continuous i⟩
  refine (fullBiasPathLaw_condExp (n := n) g).trans (Eventually.of_forall fun x => ?_)
  exact (fullBiasCompactKernel_shock_moments (x n)).1 i

/-- The full transition preserves the original conditional law of all
three protected seed bits, given the entire available state history. -/
theorem fullBiasPathLaw_condExp_pairSeed {d n : ℕ} (g : BiasInnovationSeed → ℝ) :
    (fullBiasPathLaw d)[fun x => g (x (n+1)).1 | fullBiasHistorySigma d n] =ᵐ[fullBiasPathLaw d]
      fun x => biasInnovationTransitionMean (x n).1.1 g := by
  have hg : Continuous g := continuous_of_discreteTopology
  let G := BoundedContinuousFunction.mkOfCompact ⟨_,
    hg.comp (continuous_fst : Continuous (Prod.fst : FullBiasCompactState d → BiasInnovationSeed))⟩
  refine (fullBiasPathLaw_condExp (n := n) G).trans (Eventually.of_forall fun x => ?_)
  exact fullBiasCompactKernel_seed_integral (x n) g

/-- Given the history of the stationary path, the complete conditional
second moment is the normalized DCC matrix from the last state. -/
theorem fullBiasPathLaw_condExp_shock_mul {d n : ℕ} (i j : Fin 2 ⊕ Fin d) :
    (fullBiasPathLaw d)[fun x => fullBiasCompactShock (x (n+1)) i * fullBiasCompactShock (x (n+1)) j |
      fullBiasHistorySigma d n] =ᵐ[fullBiasPathLaw d] fun x =>
        let Q := fullBiasRawState (x n).1 (fun k => ((x n).2 k : ℝ))
        Q i j / (Real.sqrt (Q i i) * Real.sqrt (Q j j)) := by
  let g := BoundedContinuousFunction.mkOfCompact ⟨_,
    (fullBiasCompactShock_continuous i).mul (fullBiasCompactShock_continuous j)⟩
  refine (fullBiasPathLaw_condExp (n := n) g).trans (Eventually.of_forall fun x => ?_)
  exact (fullBiasCompactKernel_shock_moments (x n)).2 i j

private def fullBiasShockHistory (d n : ℕ) (x : ℕ → FullBiasCompactState d)
    (t : Finset.Iic n) : Fin 2 ⊕ Fin d → ℝ := fullBiasCompactShock (x t.1)

/-- Information given by the standardized shocks through time `n`. -/
abbrev fullBiasShockHistorySigma (d n : ℕ) : MeasurableSpace (ℕ → FullBiasCompactState d) :=
  MeasurableSpace.comap (fullBiasShockHistory d n) inferInstance

private theorem fullBiasShockHistorySigma_le (d n : ℕ) :
    fullBiasShockHistorySigma d n ≤ fullBiasHistorySigma d n := by
  have hG : Measurable (fun (h : History (FullBiasCompactState d) n) t => fullBiasCompactShock (h t)) :=
    Measurable.of_eval fun t => Measurable.of_eval fun i =>
      (fullBiasCompactShock_continuous i).measurable.comp (measurable_pi_apply t)
  have hF : Measurable[fullBiasHistorySigma d n]
      (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n) :=
    Measurable.of_comap_le le_rfl
  exact (hG.comp hF).comap_le

private theorem fullBiasShockHistory_measurable {d n : ℕ} (i : Fin 2 ⊕ Fin d) :
    Measurable[fullBiasShockHistorySigma d n] (fun x => fullBiasCompactShock (x n) i) := by
  have hF : Measurable[fullBiasShockHistorySigma d n] (fullBiasShockHistory d n) :=
    Measurable.of_comap_le le_rfl
  let last : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hLast : Measurable[fullBiasShockHistorySigma d n] (fun x => fullBiasShockHistory d n x last) :=
    (measurable_pi_apply last).comp hF
  exact (measurable_pi_apply i).comp hLast

/-- The raw DCC state at the next date, written using the observed last shock. -/
def fullBiasPathRawState {d : ℕ} (x : ℕ → FullBiasCompactState d) (n : ℕ) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  (17/24 : ℝ) • fullBiasTarget d +
    (7/24 : ℝ) • Matrix.vecMulVec (fullBiasCompactShock (x n)) (fullBiasCompactShock (x n))

private theorem fullBiasPathRawState_measurable {d n : ℕ} (i j : Fin 2 ⊕ Fin d) :
    Measurable[fullBiasShockHistorySigma d n] (fun x => fullBiasPathRawState x n i j) := by
  unfold fullBiasPathRawState
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  exact measurable_const.add (measurable_const.mul
    ((fullBiasShockHistory_measurable i).mul (fullBiasShockHistory_measurable j)))

private theorem fullBiasPathLaw_restrict_condExp {d n : ℕ}
    {f r : (ℕ → FullBiasCompactState d) → ℝ}
    (h : (fullBiasPathLaw d)[f | fullBiasHistorySigma d n] =ᵐ[fullBiasPathLaw d] r)
    (hr : StronglyMeasurable[fullBiasShockHistorySigma d n] r) :
    (fullBiasPathLaw d)[f | fullBiasShockHistorySigma d n] =ᵐ[fullBiasPathLaw d] r := by
  have hHistory : fullBiasHistorySigma d n ≤ (inferInstance : MeasurableSpace (ℕ → FullBiasCompactState d)) :=
    (measurable_frestrictLe n : Measurable
      (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n)).comap_le
  have hShock := fullBiasShockHistorySigma_le d n
  have hi : Integrable r (fullBiasPathLaw d) := integrable_condExp.congr h
  refine (condExp_condExp_of_le hShock hHistory).symm.trans ((condExp_congr_ae h).trans ?_)
  rw [condExp_of_stronglyMeasurable (hShock.trans hHistory) hr hi]

theorem fullBiasPathLaw_condExp_observed_shock {d n : ℕ} (i : Fin 2 ⊕ Fin d) :
    (fullBiasPathLaw d)[fun x => fullBiasCompactShock (x (n+1)) i |
      fullBiasShockHistorySigma d n] =ᵐ[fullBiasPathLaw d] 0 :=
  fullBiasPathLaw_restrict_condExp (fullBiasPathLaw_condExp_shock i) stronglyMeasurable_zero

/-- The original DCC conditional covariance formula holds given only the
observed standardized shocks through the current date. -/
theorem fullBiasPathLaw_condExp_observed_shock_mul {d n : ℕ} (i j : Fin 2 ⊕ Fin d) :
    (fullBiasPathLaw d)[fun x => fullBiasCompactShock (x (n+1)) i * fullBiasCompactShock (x (n+1)) j |
      fullBiasShockHistorySigma d n] =ᵐ[fullBiasPathLaw d] fun x =>
        let Q := fullBiasPathRawState x n
        Q i j / (Real.sqrt (Q i i) * Real.sqrt (Q j j)) := by
  refine fullBiasPathLaw_restrict_condExp (fullBiasPathLaw_condExp_shock_mul i j) ?_
  exact ((fullBiasPathRawState_measurable i j).div
    ((fullBiasPathRawState_measurable i i).sqrt.mul (fullBiasPathRawState_measurable j j).sqrt)).stronglyMeasurable

def seedIndicator (s : BiasInnovationSeed) : BiasInnovationSeed → ℝ :=
  ({s} : Set BiasInnovationSeed).indicator (fun _ => 1)

private theorem biasInnovationTransitionMean_indicator (h : Bool) (s : BiasInnovationSeed) :
    biasInnovationTransitionMean h (seedIndicator s) = biasInnovationTransitionWeight h s := by
  classical
  simp [biasInnovationTransitionMean, seedIndicator, Set.indicator_apply, mul_ite]

private theorem biasInnovationTransitionMean_sign (h : Bool) :
    biasInnovationTransitionMean h (fun s => biasSign s.1) = 10625/32256 + (175/576 : ℝ)*biasSign h := by
  cases h <;> norm_num [biasInnovationTransitionMean, biasInnovationTransitionWeight, BiasInnovationSeed,
    Fintype.sum_prod_type, Fintype.sum_bool, biasSign]

private theorem stationaryPairSeed_singleton {Ω : Type*} {M : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {U V : Ω → BiasInnovationSeed} (hU : Measurable U) (hV : Measurable V)
    (hstat : μ.map V = μ.map U) (hM : M ≤ mΩ)
    (hcond : ∀ g : BiasInnovationSeed → ℝ, μ[fun ω => g (V ω) | M] =ᵐ[μ]
      fun ω => biasInnovationTransitionMean (U ω).1 g) (s : BiasInnovationSeed) :
    (μ.map U).real {s} = (1+(10625/22456 : ℝ)*biasSign s.1)/8 := by
  have hEq (g : BiasInnovationSeed → ℝ) : (∫ ω, g (U ω) ∂μ) =
      ∫ ω, biasInnovationTransitionMean (U ω).1 g ∂μ := by
    have hg : Measurable g := Measurable.of_discrete
    calc
      _ = ∫ q, g q ∂μ.map U := (integral_map hU.aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ q, g q ∂μ.map V := by rw [hstat]
      _ = ∫ ω, g (V ω) ∂μ := integral_map hV.aemeasurable hg.aestronglyMeasurable
      _ = ∫ ω, μ[fun w => g (V w) | M] ω ∂μ := (integral_condExp hM).symm
      _ = _ := integral_congr_ae (hcond g)
  let H (ω : Ω) := biasSign (U ω).1
  have hi : Integrable H μ := Integrable.of_bound
    ((Measurable.of_discrete : Measurable biasSign).comp hU.fst).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simp [H, Real.norm_eq_abs, biasSign_abs])
  have hm : (∫ ω, H ω ∂μ) = 10625/22456 := by
    have e := hEq (fun q => biasSign q.1)
    simp_rw [biasInnovationTransitionMean_sign] at e
    change (∫ ω, H ω ∂μ) = ∫ ω, (10625/32256 : ℝ) + (175/576 : ℝ)*H ω ∂μ at e
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul] at e
    simp only [probReal_univ, one_smul] at e
    linarith
  rw [← integral_indicator_one (measurableSet_singleton s)]
  change (∫ q, seedIndicator s q ∂μ.map U) = _
  rw [integral_map hU.aemeasurable (Measurable.of_discrete : Measurable (seedIndicator s)).aestronglyMeasurable,
    hEq]
  simp_rw [biasInnovationTransitionMean_indicator]
  have hw (q : Bool) : biasInnovationTransitionWeight q s =
      ((1+(10625/32256 : ℝ)*biasSign s.1)/8) + (175/576*biasSign s.1/8)*biasSign q := by
    unfold biasInnovationTransitionWeight
    ring
  simp_rw [hw]
  change (∫ ω, ((1+(10625/32256 : ℝ)*biasSign s.1)/8) + (175/576*biasSign s.1/8)*H ω ∂μ) = _
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul, hm]
  simp only [probReal_univ, one_smul]
  ring

private theorem fullBiasPathLaw_pair_initial (d : ℕ) :
    (fullBiasPathLaw d).map (fun x => (x 0).1) = biasPathLaw.map (biasPairSeed 0) := by
  apply ext_iff_measureReal_singleton.2
  intro s
  have hF (n : ℕ) : Measurable (fun x : ℕ → FullBiasCompactState d => (x n).1) :=
    measurable_fst.comp (measurable_pi_apply n)
  have hfull : (fullBiasPathLaw d).map (fun x => (x 1).1) = (fullBiasPathLaw d).map (fun x => (x 0).1) := by
    have hs := fullBiasPathLaw_shift d
    have h := congrArg (Measure.map (fun x : ℕ → FullBiasCompactState d => (x 0).1)) hs.map_eq
    rwa [Measure.map_map (hF 0) hs.measurable] at h
  have horig : biasPathLaw.map (biasPairSeed 1) = biasPathLaw.map (biasPairSeed 0) := by
    have hs : Measurable (fun (ω : SeedPath 3) j => ω (j+1)) := by fun_prop
    have h := congrArg (Measure.map (biasPairSeed 0)) (IIDSourceProcess.shift_law biasSeedLaw 1)
    rw [Measure.map_map (biasPairSeed_measurable _) hs] at h
    have he : biasPairSeed 0 ∘ (fun (ω : SeedPath 3) j => ω (j+1)) = biasPairSeed 1 := by
      funext ω
      simp only [Function.comp_def, biasPairSeed, copyPath_shift, zero_add]
    rw [he] at h
    exact h
  have hM : fullBiasHistorySigma d 0 ≤ (inferInstance : MeasurableSpace (ℕ → FullBiasCompactState d)) :=
    (measurable_frestrictLe 0 : Measurable
      (frestrictLe 0 : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) 0)).comap_le
  have hc (g : BiasInnovationSeed → ℝ) : biasPathLaw[fun ω => g (biasPairSeed 1 ω) | seedPast 3 1]
      =ᵐ[biasPathLaw] fun ω => biasInnovationTransitionMean (biasPairSeed 0 ω).1 g := by
    simpa only [sub_self] using biasPairSeed_condMean_seedPast 1 g
  rw [stationaryPairSeed_singleton (fullBiasPathLaw d) (hF 0) (hF 1) hfull hM
      (fullBiasPathLaw_condExp_pairSeed (n := 0)) s,
    stationaryPairSeed_singleton biasPathLaw (biasPairSeed_measurable 0) (biasPairSeed_measurable 1)
      horig (seedPast_le 3 1) hc s]

def pairPrefix {Ω : Type*} (p : ℕ → Ω → BiasInnovationSeed) (n : ℕ) (w : Ω) :
    History BiasInnovationSeed n := fun i => p i.1 w

theorem pairPrefix_next_mass {Ω : Type*} {M : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (p : ℕ → Ω → BiasInnovationSeed) (n : ℕ)
    (hM : M ≤ mΩ) (hH : Measurable[M] (pairPrefix p n)) (hY : Measurable (p (n+1)))
    (h : History BiasInnovationSeed n) (s : BiasInnovationSeed)
    (hcond : μ[fun w => seedIndicator s (p (n+1) w) | M] =ᵐ[μ] fun w =>
      biasInnovationTransitionMean (p n w).1 (seedIndicator s)) :
    (μ.map (fun w => (pairPrefix p n w, p (n+1) w))).real {(h,s)} =
      (μ.map (pairPrefix p n)).real {h} * biasInnovationTransitionWeight (historyLast h).1 s := by
  let E := (pairPrefix p n) ⁻¹' {h}
  let R := (p (n+1)) ⁻¹' {s}
  let F (w : Ω) := seedIndicator s (p (n+1) w)
  have hE : MeasurableSet[M] E := hH (measurableSet_singleton h)
  have hHm : Measurable (pairPrefix p n) := hH.mono hM le_rfl
  have hR : MeasurableSet R := hY (measurableSet_singleton s)
  have hFe : F = R.indicator (1 : Ω → ℝ) := by
    funext w
    by_cases hw : p (n+1) w = s <;> simp [F, R, seedIndicator, Set.indicator_apply, hw]
  have hi : Integrable F μ := hFe ▸ (integrable_const (1 : ℝ)).indicator hR
  have hEq : (fun w => (pairPrefix p n w, p (n+1) w)) ⁻¹' {(h,s)} = E ∩ R := by
    ext w
    simp [E, R, Prod.ext_iff]
  calc
    _ = ∫ w in E, F w ∂μ := by
      rw [measureReal_def, Measure.map_apply (hHm.prodMk hY) (measurableSet_singleton _), hEq,
        hFe, integral_indicator_one hR, measureReal_restrict_apply hR, Set.inter_comm, measureReal_def]
    _ = ∫ w in E, μ[F | M] w ∂μ := (setIntegral_condExp hM hi hE).symm
    _ = ∫ _ in E, biasInnovationTransitionWeight (historyLast h).1 s ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hcond, ae_restrict_mem (hM E hE)] with w hq hw
      have hLast : p n w = historyLast h := congrArg historyLast (Set.mem_singleton_iff.mp hw)
      rw [hq, biasInnovationTransitionMean_indicator, hLast]
    _ = _ := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      simp only [measureReal_def, Measure.map_apply hHm (measurableSet_singleton h), E]

private theorem fullBiasPathLaw_pairPrefix (d n : ℕ) :
    (fullBiasPathLaw d).map (pairPrefix (fun n x => (x n).1) n) =
      biasPathLaw.map (pairPrefix (fun n => biasPairSeed n) n) := by
  let P := fullBiasPathLaw d
  let p (n : ℕ) (x : ℕ → FullBiasCompactState d) := (x n).1
  let q (n : ℕ) (ω : SeedPath 3) := biasPairSeed (n : ℤ) ω
  change P.map (pairPrefix p n) = biasPathLaw.map (pairPrefix q n)
  induction n with
  | zero =>
    let f (s : BiasInnovationSeed) : History BiasInnovationSeed 0 := fun _ => s
    have hf : Measurable f := Measurable.of_discrete
    have hp : Measurable (p 0) := measurable_fst.comp (measurable_pi_apply 0)
    have hq : Measurable (q 0) := biasPairSeed_measurable 0
    have he {Ω' : Type} (r : ℕ → Ω' → BiasInnovationSeed) : pairPrefix r 0 = f ∘ r 0 := by
      funext w i
      have h := Finset.mem_Iic.mp i.2
      have h0 : i.1 = 0 := by omega
      simp [pairPrefix, f, h0]
    rw [he p, he q, ← Measure.map_map hf hp, ← Measure.map_map hf hq]
    exact congrArg (Measure.map f) (fullBiasPathLaw_pair_initial d)
  | succ n ih =>
    let U (x : ℕ → FullBiasCompactState d) := (pairPrefix p n x, p (n+1) x)
    let V (ω : SeedPath 3) := (pairPrefix q n ω, q (n+1) ω)
    have hM : fullBiasHistorySigma d n ≤ (inferInstance : MeasurableSpace (ℕ → FullBiasCompactState d)) :=
      (measurable_frestrictLe n : Measurable
        (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n)).comap_le
    have hpH : Measurable[fullBiasHistorySigma d n] (pairPrefix p n) := by
      have hF : Measurable[fullBiasHistorySigma d n]
          (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n) :=
        Measurable.of_comap_le le_rfl
      have hg : Measurable (fun (w : History (FullBiasCompactState d) n) (i : Finset.Iic n) => (w i).1) :=
        Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
      exact hg.comp hF
    have hqH : Measurable[seedPast 3 ((n : ℤ)+1)] (pairPrefix q n) := by
      let : MeasurableSpace (SeedPath 3) := seedPast 3 ((n : ℤ)+1)
      have hqCoordinate (i : Finset.Iic n) : Measurable[seedPast 3 ((n : ℤ)+1)]
          (fun w : SeedPath 3 => pairPrefix q n w i) := by
        have hi := Finset.mem_Iic.mp i.2
        exact biasPairSeed_measurable_past ((n : ℤ)+1) (i.1 : ℤ) (by omega)
      exact Measurable.of_eval hqCoordinate
    have hpY : Measurable (p (n+1)) := measurable_fst.comp (measurable_pi_apply (n+1))
    have hqY : Measurable (q (n+1)) := biasPairSeed_measurable _
    have hJoint : P.map U = biasPathLaw.map V := by
      apply ext_iff_measureReal_singleton.2
      rintro ⟨h,s⟩
      have hp := pairPrefix_next_mass P p n hM hpH hpY h s
        (fullBiasPathLaw_condExp_pairSeed (n := n) (seedIndicator s))
      have hc : biasPathLaw[fun w => seedIndicator s (q (n+1) w) | seedPast 3 ((n : ℤ)+1)]
          =ᵐ[biasPathLaw] fun w => biasInnovationTransitionMean (q n w).1 (seedIndicator s) := by
        simpa only [q, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
          biasPairSeed_condMean_seedPast ((n : ℤ)+1) (seedIndicator s)
      have hq := pairPrefix_next_mass biasPathLaw q n (seedPast_le 3 _) hqH hqY h s hc
      change (P.map U).real {(h,s)} = _ at hp
      change (biasPathLaw.map V).real {(h,s)} = _ at hq
      rw [hp, hq, ih]
    have hA := appendHistory_measurable (X := BiasInnovationSeed) n
    have hPush := congrArg (Measure.map (appendHistory n)) hJoint
    rw [Measure.map_map hA ((hpH.mono hM le_rfl).prodMk hpY),
      Measure.map_map hA ((hqH.mono (seedPast_le _ _) le_rfl).prodMk hqY)] at hPush
    have happ {Ω' : Type} (r : ℕ → Ω' → BiasInnovationSeed) :
        appendHistory n ∘ (fun w => (pairPrefix r n w, r (n+1) w)) = pairPrefix r (n+1) :=
      funext fun w => appendHistory_prefix (fun i => r i w) n
    rwa [happ p, happ q] at hPush

/-- The full stationary trajectory projects onto exactly the original
bivariate seed process at all nonnegative times. -/
theorem fullBiasPathLaw_pairSeeds (d : ℕ) :
    (fullBiasPathLaw d).map (fun x n => (x n).1) =
      biasPathLaw.map (fun ω (n : ℕ) => biasPairSeed (n : ℤ) ω) := by
  apply map_frestrictLe_eq_imp_eq
  intro n
  have hp : Measurable (fun (x : ℕ → FullBiasCompactState d) (k : ℕ) => (x k).1) :=
    Measurable.of_eval fun k => measurable_fst.comp (measurable_pi_apply k)
  have hq : Measurable (fun (ω : SeedPath 3) (k : ℕ) => biasPairSeed (k : ℤ) ω) :=
    Measurable.of_eval fun k => biasPairSeed_measurable _
  rw [Measure.map_map (measurable_frestrictLe n) hp, Measure.map_map (measurable_frestrictLe n) hq]
  exact fullBiasPathLaw_pairPrefix d n

/-- The protected standardized shocks have the same entire sample law as
the original bivariate process. -/
theorem fullBiasPathLaw_pairShocks (d : ℕ) :
    (fullBiasPathLaw d).map (fun x (n : ℕ) (i : Fin 2) => fullBiasCompactShock (x n) (Sum.inl i)) =
      biasPathLaw.map (fun ω (n : ℕ) => biasShockPath (n : ℤ) ω) := by
  let f (p : ℕ → BiasInnovationSeed) (n : ℕ) :=
    biasInnovation (p n).1 (p n).2.1 (p n).2.2
  have hf : Measurable f := Measurable.of_eval fun (n : ℕ) =>
    (Measurable.of_discrete : Measurable (fun s : BiasInnovationSeed =>
      biasInnovation s.1 s.2.1 s.2.2)).comp (measurable_pi_apply n)
  have hp : Measurable (fun (x : ℕ → FullBiasCompactState d) (k : ℕ) => (x k).1) :=
    Measurable.of_eval fun k => measurable_fst.comp (measurable_pi_apply k)
  have hq : Measurable (fun (ω : SeedPath 3) (k : ℕ) => biasPairSeed (k : ℤ) ω) :=
    Measurable.of_eval fun k => biasPairSeed_measurable _
  have h := congrArg (Measure.map f) (fullBiasPathLaw_pairSeeds d)
  rw [Measure.map_map hf hp, Measure.map_map hf hq] at h
  exact h

/-- The discrepancy between the original DCC target and the unconditional
second moment of the pair persists in every full dimension. -/
theorem fullBiasPathLaw_pair_second (d n : ℕ) (i j : Fin 2) :
    (∫ x, fullBiasCompactShock (x n) (Sum.inl i) * fullBiasCompactShock (x n) (Sum.inl j) ∂fullBiasPathLaw d) =
      biasDccTarget (425/3208) i j := by
  let g (z : ℕ → Fin 2 → ℝ) := z n i * z n j
  have hEval (l : Fin 2) : Measurable (fun z : ℕ → Fin 2 → ℝ => z n l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply n)
  have hg : Measurable g := (hEval i).mul (hEval j)
  have hp : Measurable (fun (x : ℕ → FullBiasCompactState d) (k : ℕ) (l : Fin 2) =>
      fullBiasCompactShock (x k) (Sum.inl l)) := Measurable.of_eval fun k => Measurable.of_eval fun l =>
    (fullBiasCompactShock_continuous (Sum.inl l)).measurable.comp (measurable_pi_apply k)
  have hq : Measurable (fun (x : SeedPath 3) (k : ℕ) => biasShockPath (k : ℤ) x) :=
    Measurable.of_eval fun k => biasShockPath_measurable _
  have h := congrArg (fun m : Measure (ℕ → Fin 2 → ℝ) => ∫ z, g z ∂m) (fullBiasPathLaw_pairShocks d)
  rw [integral_map hp.aemeasurable hg.aestronglyMeasurable,
    integral_map hq.aemeasurable hg.aestronglyMeasurable] at h
  change _ = biasPopulationTarget (n : ℤ) i j at h
  rwa [biasPopulationTarget_eq] at h

/-- The overall population covariance has the protected bivariate block
and an identity on the auxiliary coordinates. -/
theorem fullBiasPathLaw_population_covariance (d n : ℕ) :
    (Matrix.of fun i j : Fin 2 ⊕ Fin d =>
      ∫ x, fullBiasCompactShock (x n) i * fullBiasCompactShock (x n) j ∂fullBiasPathLaw d) =
      Matrix.fromBlocks (biasDccTarget (425/3208)) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact fullBiasPathLaw_pair_second d n i j
  · exact fullBiasPathLaw_aux_cross d n i j
  · simpa only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_comm (fullBiasCompactShock _ (Sum.inr i))] using (fullBiasPathLaw_aux_cross d n j i)
  · exact fullBiasPathLaw_aux_second d n i j

/-- Fixed marginal scales allow a prescribed diagonal population covariance
on the auxiliary standardized-shock coordinates. -/
theorem fullBiasPathLaw_scaled_aux_covariance (d n : ℕ) (a : Fin d → ℝ) :
    (Matrix.of fun i j => ∫ x,
      (a i * fullBiasCompactShock (x n) (Sum.inr i)) *
        (a j * fullBiasCompactShock (x n) (Sum.inr j)) ∂fullBiasPathLaw d) =
      Matrix.diagonal (fun i => (a i)^2) := by
  ext i j
  rw [Matrix.of_apply, Matrix.diagonal_apply]
  have h (x : ℕ → FullBiasCompactState d) :
      (a i * fullBiasCompactShock (x n) (Sum.inr i)) *
        (a j * fullBiasCompactShock (x n) (Sum.inr j)) =
      (a i*a j)*(fullBiasCompactShock (x n) (Sum.inr i)*fullBiasCompactShock (x n) (Sum.inr j)) := by ring
  simp_rw [h]
  rw [integral_const_mul, fullBiasPathLaw_aux_second, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [pow_two]
  · simp [hij]

def fullPairPath {d : ℕ} (x : ℕ → FullBiasCompactState d) (n : ℕ) : BiasInnovationSeed := (x n).1

def originalPairPath (ω : SeedPath 3) (n : ℕ) : BiasInnovationSeed := biasPairSeed (n : ℤ) ω

theorem fullPairPath_measurable (d : ℕ) : Measurable (fullPairPath (d := d)) :=
  Measurable.of_eval fun n => measurable_fst.comp (measurable_pi_apply n)

theorem originalPairPath_measurable : Measurable originalPairPath :=
  Measurable.of_eval fun _ => biasPairSeed_measurable _

private instance (d : ℕ) : Nonempty (FullBiasCompactState d) :=
  ⟨(false, false, false), fun _ => ⟨0, neg_nonpos.mpr fullBiasStateRadius_nonneg,
    fullBiasStateRadius_nonneg⟩⟩

def conditionOnPairPath (d : ℕ) : Kernel (ℕ → BiasInnovationSeed) (ℕ → FullBiasCompactState d) :=
  condDistrib id (fullPairPath (d := d)) (fullBiasPathLaw d)

private instance (d : ℕ) : IsMarkovKernel (conditionOnPairPath d) := by
  unfold conditionOnPairPath
  infer_instance

/-- Put the original two-sided packet process and the full stationary
trajectory on the same probability space. The full path is drawn
conditionally on the original path of protected seeds. -/
def fullBiasCoupledPathLaw (d : ℕ) : Measure (SeedPath 3 × (ℕ → FullBiasCompactState d)) :=
  biasPathLaw ⊗ₘ (conditionOnPairPath d).comap originalPairPath originalPairPath_measurable

instance (d : ℕ) : IsProbabilityMeasure (fullBiasCoupledPathLaw d) := by
  unfold fullBiasCoupledPathLaw
  infer_instance

theorem fullBiasCoupledPathLaw_fst (d : ℕ) :
    MeasurePreserving Prod.fst (fullBiasCoupledPathLaw d) biasPathLaw :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

theorem fullBiasCoupledPathLaw_snd (d : ℕ) :
    MeasurePreserving Prod.snd (fullBiasCoupledPathLaw d) (fullBiasPathLaw d) := by
  refine ⟨measurable_snd, ?_⟩
  change (fullBiasCoupledPathLaw d).snd = _
  rw [fullBiasCoupledPathLaw, Measure.snd_compProd]
  change biasPathLaw.bind (fun ω => conditionOnPairPath d (originalPairPath ω)) = _
  rw [← Measure.bind_map originalPairPath_measurable.aemeasurable (conditionOnPairPath d).aemeasurable]
  have h := (fullBiasPathLaw_pairSeeds d).symm
  change biasPathLaw.map originalPairPath = (fullBiasPathLaw d).map fullPairPath at h
  rw [h, conditionOnPairPath,
    condDistrib_comp_map (fullPairPath_measurable d).aemeasurable aemeasurable_id, Measure.map_id]

/-- The two protected coordinates agree at every sampled date on a common
probability space, with both original marginal laws intact. -/
theorem fullBiasCoupledPathLaw_pairShocks (d : ℕ) :
    ∀ᵐ w ∂fullBiasCoupledPathLaw d, ∀ (n : ℕ) (i : Fin 2),
      fullBiasCompactShock (w.2 n) (Sum.inl i) = biasShockPath (n : ℤ) w.1 i := by
  let P := fullBiasPathLaw d
  let f := Prod.map originalPairPath (id : (ℕ → FullBiasCompactState d) → (ℕ → FullBiasCompactState d))
  let G (x : ℕ → FullBiasCompactState d) := (fullPairPath x,x)
  have hf : Measurable f := originalPairPath_measurable.prodMap measurable_id
  have hG : Measurable G := (fullPairPath_measurable d).prodMk measurable_id
  have h := compProd_map_history biasPathLaw (conditionOnPairPath d) originalPairPath originalPairPath_measurable
  change (fullBiasCoupledPathLaw d).map f = biasPathLaw.map originalPairPath ⊗ₘ conditionOnPairPath d at h
  have heq : biasPathLaw.map originalPairPath = P.map fullPairPath := (fullBiasPathLaw_pairSeeds d).symm
  rw [heq, conditionOnPairPath, compProd_map_condDistrib (fullPairPath_measurable d).aemeasurable
    aemeasurable_id] at h
  have hAgreement : ∀ᵐ z ∂P.map G, z.1 = fullPairPath z.2 := by
    apply (ae_map_iff hG.aemeasurable (measurableSet_eq_fun measurable_fst
      ((fullPairPath_measurable d).comp measurable_snd))).2
    exact Eventually.of_forall fun _ => rfl
  have hAgreement' : ∀ᵐ z ∂(fullBiasCoupledPathLaw d).map f, z.1 = fullPairPath z.2 := h.symm ▸ hAgreement
  filter_upwards [ae_of_ae_map hf.aemeasurable hAgreement'] with w hw
  intro n i
  have hn : biasPairSeed (n : ℤ) w.1 = (w.2 n).1 := congrFun hw n
  change _ = biasInnovation (biasPairSeed (n : ℤ) w.1).1
    (biasPairSeed (n : ℤ) w.1).2.1 (biasPairSeed (n : ℤ) w.1).2.2 i
  rw [hn]
  rfl

def truncatePairHistory {n m : ℕ} (h : n ≤ m) (s : History BiasInnovationSeed m) :
    History BiasInnovationSeed n := fun i => s ⟨i.val,Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.property).trans h)⟩

theorem fullPairPath_prefix_measurable (d n : ℕ) :
    Measurable[fullBiasHistorySigma d n] (frestrictLe n ∘ fullPairPath (d := d)) := by
  have hF : Measurable[fullBiasHistorySigma d n]
      (frestrictLe n : (ℕ → FullBiasCompactState d) → History (FullBiasCompactState d) n) :=
    Measurable.of_comap_le le_rfl
  have hP : Measurable (fun (z : History (FullBiasCompactState d) n) i => (z i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  exact hP.comp hF

private theorem fullPairPath_prefix_next_restrict (d m : ℕ)
    (A : Set (ℕ → FullBiasCompactState d)) (hA : MeasurableSet[fullBiasHistorySigma d m] A)
    (s : History BiasInnovationSeed (m+1)) :
    (((fullBiasPathLaw d).restrict A).map (frestrictLe (m+1) ∘ fullPairPath)).real {s} =
      (((fullBiasPathLaw d).restrict A).map (frestrictLe m ∘ fullPairPath)).real
        {truncatePairHistory (Nat.le_succ m) s} *
          biasInnovationTransitionWeight (historyLast (truncatePairHistory (Nat.le_succ m) s)).1 (historyLast s) := by
  let P := fullBiasPathLaw d
  let p (j : ℕ) (x : ℕ → FullBiasCompactState d) := (x j).1
  let h := truncatePairHistory (Nat.le_succ m) s
  let r := historyLast s
  have hR : Measurable (p (m+1)) := measurable_fst.comp
    (measurable_pi_apply (X := fun _ : ℕ => FullBiasCompactState d) (m+1))
  let F (x : ℕ → FullBiasCompactState d) := seedIndicator r (p (m+1) x)
  have hM := fullBiasHistorySigma_le d m
  have hPfx := fullPairPath_prefix_measurable d m
  have hF : Integrable F P := by
    have he : F = ((p (m+1)) ⁻¹' {r}).indicator (1 : (ℕ → FullBiasCompactState d) → ℝ) := by
      funext x
      by_cases hx : p (m+1) x = r <;> simp [F, seedIndicator, Set.indicator_apply, hx]
    rw [he]
    exact (integrable_const _).indicator (hR (measurableSet_singleton _))
  have hcond : (P.restrict A)[F | fullBiasHistorySigma d m] =ᵐ[P.restrict A] fun w =>
      biasInnovationTransitionMean (p m w).1 (seedIndicator r) :=
    (condExp_restrict_ae_eq_restrict hM hA hF).trans
      (ae_restrict_of_ae (fullBiasPathLaw_condExp_pairSeed (n := m) (seedIndicator r)))
  have hStep := pairPrefix_next_mass (P.restrict A) p m hM hPfx hR h r hcond
  have hEq : (frestrictLe (m+1) ∘ fullPairPath (d := d)) ⁻¹' {s} =
      (fun w => (pairPrefix p m w, p (m+1) w)) ⁻¹' {(h,r)} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hw
      exact ⟨congrArg (truncatePairHistory (Nat.le_succ m)) hw,congrArg historyLast hw⟩
    · rintro ⟨hw,hw'⟩
      funext i
      have hi := Finset.mem_Iic.mp i.property
      by_cases hj : i.val ≤ m
      · exact congrFun hw ⟨i.val,Finset.mem_Iic.mpr hj⟩
      · have hj' : i.val = m+1 := by omega
        have he : i = ⟨m+1,Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hj'
        subst i
        exact hw'
  rw [measureReal_def, Measure.map_apply
    ((measurable_frestrictLe (m+1)).comp (fullPairPath_measurable d)) (measurableSet_singleton _), hEq]
  have hMap : Measurable (fun w => (pairPrefix p m w, p (m+1) w)) := (hPfx.mono hM le_rfl).prodMk hR
  rw [measureReal_def, Measure.map_apply hMap (measurableSet_singleton _)] at hStep
  exact hStep

private def fullPairHistoryRatio (d n : ℕ) (A : Set (ℕ → FullBiasCompactState d))
    (s : History BiasInnovationSeed n) : ℝ :=
  let f := frestrictLe n ∘ fullPairPath (d := d)
  (((fullBiasPathLaw d).restrict A).map f).real {s} / ((fullBiasPathLaw d).map f).real {s}

private theorem fullPairHistoryRatio_nonneg (d n : ℕ) (A : Set (ℕ → FullBiasCompactState d))
    (s : History BiasInnovationSeed n) : 0 ≤ fullPairHistoryRatio d n A s :=
  div_nonneg measureReal_nonneg measureReal_nonneg

private theorem fullPairHistoryRatio_mul_mass (d n m : ℕ) (hm : n ≤ m)
    (A : Set (ℕ → FullBiasCompactState d)) (hA : MeasurableSet[fullBiasHistorySigma d n] A)
    (s : History BiasInnovationSeed m) :
    (((fullBiasPathLaw d).restrict A).map (frestrictLe m ∘ fullPairPath)).real {s} =
      fullPairHistoryRatio d n A (truncatePairHistory hm s) *
        ((fullBiasPathLaw d).map (frestrictLe m ∘ fullPairPath)).real {s} := by
  let P := fullBiasPathLaw d
  induction m, hm using Nat.le_induction with
  | base =>
      let F := frestrictLe n ∘ fullPairPath (d := d)
      have hF := (measurable_frestrictLe n).comp (fullPairPath_measurable d)
      let x := ((P.restrict A).map F).real {s}
      let y := (P.map F).real {s}
      have hx : x ≤ y := ENNReal.toReal_mono (measure_ne_top _ _)
        (Measure.map_mono (Measure.restrict_le_self : P.restrict A ≤ P) hF {s})
      have hId : truncatePairHistory (le_refl n) s = s := rfl
      rw [hId]
      change x = (x/y)*y
      by_cases hy : y = 0
      · have hX : x = 0 := le_antisymm (hy ▸ hx) measureReal_nonneg
        simp [hy,hX]
      · exact (div_mul_cancel₀ x hy).symm
  | succ m hm ih =>
      let cut := truncatePairHistory (Nat.le_succ m) s
      have hAm := (fullBiasHistorySigma_mono (d := d) hm) _ hA
      have hNum := fullPairPath_prefix_next_restrict d m A hAm s
      have hDen := fullPairPath_prefix_next_restrict d m Set.univ MeasurableSet.univ s
      simp only [Measure.restrict_univ] at hDen
      rw [hNum,hDen,ih cut,mul_assoc]
      rfl

set_option maxHeartbeats 1100000 in
private theorem fullPairPath_restrict_density (d n : ℕ)
    (A : Set (ℕ → FullBiasCompactState d)) (hA : MeasurableSet[fullBiasHistorySigma d n] A) :
    ((fullBiasPathLaw d).restrict A).map fullPairPath =
      ((fullBiasPathLaw d).map fullPairPath).withDensity
        (fun q => ENNReal.ofReal (fullPairHistoryRatio d n A (frestrictLe n q))) := by
  let P := fullBiasPathLaw d
  let μ := P.map fullPairPath
  let ν := (P.restrict A).map fullPairPath
  let q (z : ℕ → BiasInnovationSeed) := ENNReal.ofReal (fullPairHistoryRatio d n A (frestrictLe n z))
  let weighted := μ.withDensity q
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hν : IsFiniteMeasure ν := inferInstance
  have hq : Measurable q := (Measurable.of_discrete : Measurable (ENNReal.ofReal ∘ fullPairHistoryRatio d n A)).comp
    (measurable_frestrictLe n)
  have hMass (m : ℕ) (hm : n ≤ m) (s : History BiasInnovationSeed m) :
      (ν.map (frestrictLe m)) {s} = (weighted.map (frestrictLe m)) {s} := by
    let B := (frestrictLe m : (ℕ → BiasInnovationSeed) → History BiasInnovationSeed m) ⁻¹' {s}
    let r := fullPairHistoryRatio d n A (truncatePairHistory hm s)
    have hr : 0 ≤ r := fullPairHistoryRatio_nonneg d n A _
    have hB : MeasurableSet B := (measurable_frestrictLe m) (measurableSet_singleton _)
    have hC : q =ᵐ[μ.restrict B] fun _ => ENNReal.ofReal r := by
      filter_upwards [ae_restrict_mem hB] with z hz
      have hz' : frestrictLe m z = s := Set.mem_singleton_iff.mp hz
      have hCut : frestrictLe n z = truncatePairHistory hm s := congrArg (truncatePairHistory hm) hz'
      simp only [q,r,hCut]
    have hCalc : (weighted.map (frestrictLe m)) {s} = ENNReal.ofReal r * (μ.map (frestrictLe m)) {s} := by
      rw [Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton _),
        show weighted B = μ.withDensity q B from rfl, withDensity_apply q hB, lintegral_congr_ae hC,
        setLIntegral_const, Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton _)]
    rw [hCalc]
    have hνFin : (ν.map (frestrictLe m)) {s} ≠ ∞ := measure_ne_top _ _
    have hμFin : (μ.map (frestrictLe m)) {s} ≠ ∞ := measure_ne_top _ _
    apply (ENNReal.toReal_eq_toReal_iff' hνFin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμFin)).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, show ν.map (frestrictLe m) =
        (P.restrict A).map (frestrictLe m ∘ fullPairPath) from Measure.map_map (measurable_frestrictLe _)
          (fullPairPath_measurable d), show μ.map (frestrictLe m) =
        P.map (frestrictLe m ∘ fullPairPath) from Measure.map_map (measurable_frestrictLe _) (fullPairPath_measurable d)]
    exact fullPairHistoryRatio_mul_mass d n m hm A hA s
  have hEq (m : ℕ) (hm : n ≤ m) : ν.map (frestrictLe m) = weighted.map (frestrictLe m) :=
    Measure.ext_of_singleton (hMass m hm)
  apply map_frestrictLe_eq_imp_eq
  intro m
  by_cases hm : n ≤ m
  · exact hEq m hm
  · let f := truncatePairHistory (le_of_not_ge hm)
    have hf : Measurable f := Measurable.of_discrete
    have hc : (frestrictLe m : (ℕ → BiasInnovationSeed) → History BiasInnovationSeed m) = f ∘ frestrictLe n := rfl
    rw [hc, ← Measure.map_map hf (measurable_frestrictLe n), ← Measure.map_map hf (measurable_frestrictLe n), hEq n le_rfl]

/-- For an event determined by the full state history through `n`, its
conditional probability given the entire protected path depends only on
protected states through `n`. Future protected states disclose no more. -/
theorem fullBiasConditionalHistory_uses_pair_prefix (d n : ℕ)
    (A : Set (ℕ → FullBiasCompactState d)) (hA : MeasurableSet[fullBiasHistorySigma d n] A) :
    ∃ q : History BiasInnovationSeed n → ℝ≥0∞,
      (fun ω => conditionOnPairPath d (originalPairPath ω) A) =ᵐ[biasPathLaw]
        fun ω => q (frestrictLe n (originalPairPath ω)) := by
  let P := fullBiasPathLaw d
  let μ := P.map fullPairPath
  let κ := conditionOnPairPath d
  let f (z : ℕ → BiasInnovationSeed) := κ z A
  let q (s : History BiasInnovationSeed n) := ENNReal.ofReal (fullPairHistoryRatio d n A s)
  let y (z : ℕ → BiasInnovationSeed) := q (frestrictLe n z)
  have hS := fullBiasHistorySigma_le d n A hA
  have hF : Measurable f := κ.measurable_coe hS
  have hY : Measurable y := (Measurable.of_discrete : Measurable q).comp (measurable_frestrictLe n)
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hD : μ.withDensity f = (P.restrict A).map fullPairPath := by
    ext S hS'
    rw [withDensity_apply f hS', Measure.map_apply (fullPairPath_measurable d) hS', Measure.restrict_apply
      ((fullPairPath_measurable d) hS')]
    have h := congrArg (fun ν : Measure ((ℕ → BiasInnovationSeed) × (ℕ → FullBiasCompactState d)) => ν (S ×ˢ A))
      (compProd_map_condDistrib (μ := P) (fullPairPath_measurable d).aemeasurable aemeasurable_id)
    change (μ ⊗ₘ κ) (S ×ˢ A) = (P.map (fun x => (fullPairPath x,x))) (S ×ˢ A) at h
    have hMap : Measurable (fun x : ℕ → FullBiasCompactState d => (fullPairPath x,x)) :=
      (fullPairPath_measurable d).prodMk measurable_id
    rw [Measure.compProd_apply_prod hS' hS, Measure.map_apply hMap (hS'.prod hS)] at h
    exact h
  have he : f =ᵐ[μ] y := (withDensity_eq_iff_of_sigmaFinite hF.aemeasurable hY.aemeasurable).1
    (hD.trans (fullPairPath_restrict_density d n A hA))
  have hLaw : biasPathLaw.map originalPairPath = μ := (fullBiasPathLaw_pairSeeds d).symm
  exact ⟨q,ae_of_ae_map (μ := biasPathLaw) (p := fun z => f z = y z) originalPairPath_measurable.aemeasurable
    (hLaw.symm ▸ he)⟩

/-- The old packet history and the full coupled state history available
before prediction of date `n+1`. -/
abbrev fullBiasCoupledPast (d n : ℕ) : MeasurableSpace (SeedPath 3 × (ℕ → FullBiasCompactState d)) :=
  @Prod.instMeasurableSpace _ _ (seedPast 3 ((n : ℤ)+1)) (fullBiasHistorySigma d n)

theorem fullBiasCoupledPast_le (d n : ℕ) : fullBiasCoupledPast d n ≤
    (inferInstance : MeasurableSpace (SeedPath 3 × (ℕ → FullBiasCompactState d))) :=
  sup_le_sup (MeasurableSpace.comap_mono (seedPast_le 3 _))
    (MeasurableSpace.comap_mono (fullBiasHistorySigma_le d n))

theorem originalPairPrefix_measurable_past (n : ℕ) :
    Measurable[seedPast 3 ((n : ℤ)+1)] (frestrictLe n ∘ originalPairPath) := by
  let : MeasurableSpace (SeedPath 3) := seedPast 3 ((n : ℤ)+1)
  apply Measurable.of_eval
  intro i
  have hi := Finset.mem_Iic.mp i.property
  exact biasPairSeed_measurable_past ((n : ℤ)+1) (i.val : ℤ) (by omega)

private theorem coupled_setIntegral_rect_fst (d : ℕ) {A : Set (SeedPath 3)}
    {B : Set (ℕ → FullBiasCompactState d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : SeedPath 3 → ℝ} (hf : Integrable f biasPathLaw) :
    ∫ w in A ×ˢ B, f w.1 ∂fullBiasCoupledPathLaw d =
      ∫ ω in A, ((conditionOnPairPath d (originalPairPath ω)).real B)*f ω ∂biasPathLaw := by
  have hi := (fullBiasCoupledPathLaw_fst d).integrable_comp_of_integrable hf
  have h := (Measure.setIntegral_compProd hA hB hi.integrableOn :
    ∫ w in A ×ˢ B, f w.1 ∂fullBiasCoupledPathLaw d =
      ∫ ω in A, ∫ _ in B, f ω ∂(conditionOnPairPath d (originalPairPath ω)) ∂biasPathLaw)
  refine h.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    change (∫ _ in B, f ω ∂(conditionOnPairPath d (originalPairPath ω))) = _
    rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]

set_option maxHeartbeats 1150000 in
/-- Adding the full state history through `n` preserves every conditional
expectation of a variable from the original packet space at that date. -/
theorem fullBiasCoupledPast_condExp_fst (d n : ℕ) {f u : SeedPath 3 → ℝ}
    (hf : Integrable f biasPathLaw) (hu : Integrable u biasPathLaw)
    (hU : Measurable[seedPast 3 ((n : ℤ)+1)] u)
    (hCond : biasPathLaw[f | seedPast 3 ((n : ℤ)+1)] =ᵐ[biasPathLaw] u) :
    (fullBiasCoupledPathLaw d)[fun w => f w.1 | fullBiasCoupledPast d n] =ᵐ[fullBiasCoupledPathLaw d]
      fun w => u w.1 := by
  let P := fullBiasCoupledPathLaw d
  let f' (z : SeedPath 3 × (ℕ → FullBiasCompactState d)) := f z.1
  let u' (z : SeedPath 3 × (ℕ → FullBiasCompactState d)) := u z.1
  have hM := fullBiasCoupledPast_le d n
  have hf' : Integrable f' P := (fullBiasCoupledPathLaw_fst d).integrable_comp_of_integrable hf
  have hu' : Integrable u' P := (fullBiasCoupledPathLaw_fst d).integrable_comp_of_integrable hu
  have hU' : Measurable[fullBiasCoupledPast d n] u' :=
    hU.comp (@measurable_fst _ _ (seedPast 3 ((n : ℤ)+1)) (fullBiasHistorySigma d n))
  have hRect (A : Set (SeedPath 3)) (B : Set (ℕ → FullBiasCompactState d))
      (hA : MeasurableSet[seedPast 3 ((n : ℤ)+1)] A) (hB : MeasurableSet[fullBiasHistorySigma d n] B) :
      ∫ z in A ×ˢ B, u' z ∂P = ∫ z in A ×ˢ B, f' z ∂P := by
    rw [coupled_setIntegral_rect_fst d (seedPast_le 3 _ _ hA) (fullBiasHistorySigma_le d n _ hB) hu,
      coupled_setIntegral_rect_fst d (seedPast_le 3 _ _ hA) (fullBiasHistorySigma_le d n _ hB) hf]
    obtain ⟨q,hq⟩ := fullBiasConditionalHistory_uses_pair_prefix d n B hB
    let W (ω : SeedPath 3) := (q (frestrictLe n (originalPairPath ω))).toReal
    have hW : Measurable[seedPast 3 ((n : ℤ)+1)] W :=
      (Measurable.of_discrete : Measurable (fun s => (q s).toReal)).comp (originalPairPrefix_measurable_past n)
    have hEq : (fun ω => (conditionOnPairPath d (originalPairPath ω)).real B) =ᵐ[biasPathLaw] W :=
      hq.fun_comp ENNReal.toReal
    have hWle : ∀ᵐ ω ∂biasPathLaw, |W ω| ≤ 1 := by
      filter_upwards [hEq] with ω hω
      rw [← hω,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hMul : Integrable (W * f) biasPathLaw := hf.abs.mono'
      (((hW.mono (seedPast_le 3 _) le_rfl).aestronglyMeasurable).mul hf.aestronglyMeasurable) <| by
      filter_upwards [hWle] with ω hω
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg (f ω)) hω
    have hPull := condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable hMul hf
    calc
      _ = ∫ ω in A, (W*u) ω ∂biasPathLaw := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hEq] with ω hω
        simp only [hω,Pi.mul_apply]
      _ = ∫ ω in A, biasPathLaw[W*f | seedPast 3 ((n : ℤ)+1)] ω ∂biasPathLaw := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hPull,ae_restrict_of_ae hCond] with ω h₁ h₂
        rw [h₁,Pi.mul_apply,Pi.mul_apply,h₂]
      _ = ∫ ω in A, (W*f) ω ∂biasPathLaw := setIntegral_condExp (seedPast_le 3 _) hMul hA
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hEq] with ω hω
        simp only [hω,Pi.mul_apply]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hM hf'
    (fun _ _ _ => hu'.integrableOn) (fun S hS _ => ?_) hU'.stronglyMeasurable.aestronglyMeasurable).symm
  have hUniv : ∫ z, u' z ∂P = ∫ z, f' z ∂P := by
    simpa only [Set.univ_prod_univ,setIntegral_univ] using hRect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  induction S, hS using MeasurableSpace.induction_on_inter
    (@generateFrom_prod _ _ (seedPast 3 ((n : ℤ)+1)) (fullBiasHistorySigma d n)).symm
    (@isPiSystem_prod _ _ (seedPast 3 ((n : ℤ)+1)) (fullBiasHistorySigma d n)) with
  | empty => simp
  | basic S hS =>
      obtain ⟨A,hA,B,hB,rfl⟩ := hS
      exact hRect A B hA hB
  | compl S hS ih => rw [setIntegral_compl (hM S hS) hu',setIntegral_compl (hM S hS) hf',hUniv,
      ih (measure_lt_top _ _)]
  | iUnion S hDisj hS ih =>
      rw [integral_iUnion (fun i => hM _ (hS i)) hDisj hu'.integrableOn,
        integral_iUnion (fun i => hM _ (hS i)) hDisj hf'.integrableOn]
      exact tsum_congr fun i => ih i (measure_lt_top _ _)

private theorem coupledVaryingReturn_bound (t : ℤ) (i : Fin 2) (ω : SeedPath 3) :
    |biasVaryingReturn t ω i| ≤ 2 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num)

private theorem coupledBiasShock_abs_le (t : ℤ) (i : Fin 2) (ω : SeedPath 3) :
    |biasShockPath t ω i| ≤ 7/5 := biasInnovation_abs_le _ _ _ _

private theorem coupledVaryingReturn_measurable_seedPast (t : ℤ) (i j : Fin 2) :
    Measurable[seedPast 3 t] (fun ω => biasVaryingCovariance t ω i j) := by
  have h : Measurable[biasShockPast t] (fun ω => biasVaryingCovariance t ω i j) := by
    simp_rw [biasVaryingCovariance_apply]
    exact (((biasVaryingVariance_measurable_past t i).sqrt).mul
      (biasVaryingVariance_measurable_past t j).sqrt).mul (biasTrueCovariance_measurable_past t i j)
  exact h.mono (biasShockPast_le t) le_rfl

theorem fullBiasCoupledPast_condMean_protected_return (d n : ℕ) (i : Fin 2) :
    (fullBiasCoupledPathLaw d)[fun ω => biasVaryingReturn ((n : ℤ)+1) ω.1 i | fullBiasCoupledPast d n]
      =ᵐ[fullBiasCoupledPathLaw d] 0 := by
  let t := (n : ℤ)+1
  let z (ω : SeedPath 3) := biasShockPath t ω i
  let g (ω : SeedPath 3) := Real.sqrt (biasVaryingVariance t ω i)
  let f (ω : SeedPath 3) := biasVaryingReturn t ω i
  have hz : Integrable z biasPathLaw := Integrable.of_bound
    (((measurable_pi_apply i).comp (biasShockPath_measurable t)).aestronglyMeasurable) (7/5)
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using coupledBiasShock_abs_le t i ω)
  have hf : Integrable f biasPathLaw := Integrable.of_bound
    (((measurable_pi_apply i).comp (biasVaryingReturn_measurable t)).aestronglyMeasurable) 2
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using coupledVaryingReturn_bound t i ω)
  have he : f = g*z := rfl
  have hG : Measurable[seedPast 3 t] g := ((biasVaryingVariance_measurable_past t i).sqrt).mono
    (biasShockPast_le t) le_rfl
  have hh : biasPathLaw[f | seedPast 3 t] =ᵐ[biasPathLaw] 0 := by
    rw [he]
    refine (condExp_mul_of_stronglyMeasurable_left hG.stronglyMeasurable (he ▸ hf) hz).trans ?_
    filter_upwards [biasShockPath_condMean_seedPast t i] with ω hw
    change (biasPathLaw[z | seedPast 3 t]) ω = 0 at hw
    simp only [Pi.mul_apply,hw,mul_zero,Pi.zero_apply]
  exact fullBiasCoupledPast_condExp_fst d n hf (integrable_const _) measurable_const hh

theorem fullBiasCoupledPast_condSecond_protected_return (d n : ℕ) (i j : Fin 2) :
    (fullBiasCoupledPathLaw d)[fun ω => biasVaryingReturn ((n : ℤ)+1) ω.1 i *
      biasVaryingReturn ((n : ℤ)+1) ω.1 j | fullBiasCoupledPast d n] =ᵐ[fullBiasCoupledPathLaw d]
      fun ω => biasVaryingCovariance ((n : ℤ)+1) ω.1 i j := by
  let t := (n : ℤ)+1
  let z (ω : SeedPath 3) := biasShockPath t ω i*biasShockPath t ω j
  let g (ω : SeedPath 3) := Real.sqrt (biasVaryingVariance t ω i)*Real.sqrt (biasVaryingVariance t ω j)
  let f (ω : SeedPath 3) := biasVaryingReturn t ω i*biasVaryingReturn t ω j
  have hm (i : Fin 2) : Measurable (fun ω => biasShockPath t ω i) :=
    (measurable_pi_apply i).comp (biasShockPath_measurable t)
  have hz : Integrable z biasPathLaw := Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable
    ((7/5)*(7/5)) (Eventually.of_forall fun ω => by
      change |biasShockPath t ω i*biasShockPath t ω j| ≤ _
      rw [abs_mul]
      exact mul_le_mul (coupledBiasShock_abs_le t i ω) (coupledBiasShock_abs_le t j ω) (abs_nonneg _) (by norm_num))
  have hfm (i : Fin 2) : Measurable (fun ω => biasVaryingReturn t ω i) :=
    (measurable_pi_apply i).comp (biasVaryingReturn_measurable t)
  have hf : Integrable f biasPathLaw := Integrable.of_bound ((hfm i).mul (hfm j)).aestronglyMeasurable 4
    (Eventually.of_forall fun ω => by
      change |biasVaryingReturn t ω i*biasVaryingReturn t ω j| ≤ 4
      rw [abs_mul]
      exact (mul_le_mul (coupledVaryingReturn_bound t i ω) (coupledVaryingReturn_bound t j ω)
        (abs_nonneg _) (by norm_num)).trans_eq (by ring))
  have he : f = g*z := by
    funext ω
    simp only [f,g,z,biasVaryingReturn,Pi.mul_apply]
    ring
  have hG : Measurable[seedPast 3 t] g := (((biasVaryingVariance_measurable_past t i).sqrt).mul
    (biasVaryingVariance_measurable_past t j).sqrt).mono (biasShockPast_le t) le_rfl
  have hh : biasPathLaw[f | seedPast 3 t] =ᵐ[biasPathLaw] fun ω => biasVaryingCovariance t ω i j := by
    rw [he]
    refine (condExp_mul_of_stronglyMeasurable_left hG.stronglyMeasurable (he ▸ hf) hz).trans ?_
    filter_upwards [biasShock_condSecond_seedPast t i j] with ω hw
    change (biasPathLaw[z | seedPast 3 t]) ω = biasTrueCovariance t ω i j at hw
    simp only [Pi.mul_apply,hw,biasVaryingCovariance_apply,g]
  exact fullBiasCoupledPast_condExp_fst d n hf (integrable_condExp.congr hh)
    (coupledVaryingReturn_measurable_seedPast t i j) hh

private def fullBiasAuxiliaryReturnHistory (d n : ℕ) (x : ℕ → FullBiasCompactState d)
    (t : Finset.Iic n) (i : Fin d) : ℝ := fullBiasCompactShock (x t.val) (Sum.inr i)

/-- Information from all available residual returns. The protected pair
has its original two-sided history, and auxiliary returns start at zero. -/
abbrev fullBiasCoupledResidualPast (d n : ℕ) : MeasurableSpace (SeedPath 3 × (ℕ → FullBiasCompactState d)) :=
  @Prod.instMeasurableSpace _ _ (biasVaryingReturnPast ((n : ℤ)+1))
    (MeasurableSpace.comap (fullBiasAuxiliaryReturnHistory d n) inferInstance)

theorem fullBiasCoupledResidualPast_le (d n : ℕ) : fullBiasCoupledResidualPast d n ≤ fullBiasCoupledPast d n := by
  have hAux : Measurable[fullBiasHistorySigma d n] (fullBiasAuxiliaryReturnHistory d n) := by
    have hG : Measurable (fun (h : History (FullBiasCompactState d) n) (t : Finset.Iic n) (i : Fin d) =>
        fullBiasCompactShock (h t) (Sum.inr i)) := Measurable.of_eval fun t => Measurable.of_eval fun i =>
      (fullBiasCompactShock_continuous (Sum.inr i)).measurable.comp (measurable_pi_apply t)
    exact hG.comp (Measurable.of_comap_le le_rfl)
  have hLeft : biasVaryingReturnPast ((n : ℤ)+1) ≤ seedPast 3 ((n : ℤ)+1) := by
    rw [biasVaryingReturnPast_eq]
    exact biasShockPast_le _
  exact sup_le_sup (MeasurableSpace.comap_mono hLeft) (MeasurableSpace.comap_mono hAux.comap_le)

theorem fullBiasCoupledResidualPast_measurable_protected (d n : ℕ) {s : ℤ} (hs : s ≤ n) :
    Measurable[fullBiasCoupledResidualPast d n] (fun w => biasVaryingReturn s w.1) := by
  have h : Measurable[biasVaryingReturnPast ((n : ℤ)+1)] (biasVaryingReturn s) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le s (le_iSup_of_le (show s ∈ Set.Iic (((n : ℤ)+1)-1) from by simpa using hs) le_rfl)
  exact h.comp (@measurable_fst _ _ (biasVaryingReturnPast ((n : ℤ)+1))
    (MeasurableSpace.comap (fullBiasAuxiliaryReturnHistory d n) inferInstance))

theorem fullBiasCoupledResidualPast_measurable_aux (d n : ℕ) {s : ℕ} (hs : s ≤ n) (i : Fin d) :
    Measurable[fullBiasCoupledResidualPast d n] (fun w => fullBiasCompactShock (w.2 s) (Sum.inr i)) := by
  let m := MeasurableSpace.comap (fullBiasAuxiliaryReturnHistory d n) inferInstance
  have h : Measurable[m] (fullBiasAuxiliaryReturnHistory d n) := Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply ⟨s,Finset.mem_Iic.mpr hs⟩).comp h)).comp
    (@measurable_snd _ _ (biasVaryingReturnPast ((n : ℤ)+1)) m)

theorem fullBiasCoupledResidualPast_condMean_protected_return (d n : ℕ) (i : Fin 2) :
    (fullBiasCoupledPathLaw d)[fun ω => biasVaryingReturn ((n : ℤ)+1) ω.1 i | fullBiasCoupledResidualPast d n]
      =ᵐ[fullBiasCoupledPathLaw d] 0 := by
  have ht := condExp_condExp_of_le (μ := fullBiasCoupledPathLaw d)
    (f := fun ω => biasVaryingReturn ((n : ℤ)+1) ω.1 i)
    (fullBiasCoupledResidualPast_le d n) (fullBiasCoupledPast_le d n)
  exact ht.symm.trans ((condExp_congr_ae (fullBiasCoupledPast_condMean_protected_return d n i)).trans (by simp))

/-- The original protected covariance is the actual conditional second
moment in the coupled model with all residual histories included. -/
theorem fullBiasCoupledResidualPast_condCovariance_protected_return (d n : ℕ) (i j : Fin 2) :
    (fullBiasCoupledPathLaw d)[fun ω => biasVaryingReturn ((n : ℤ)+1) ω.1 i *
      biasVaryingReturn ((n : ℤ)+1) ω.1 j | fullBiasCoupledResidualPast d n] =ᵐ[fullBiasCoupledPathLaw d]
      fun ω => biasVaryingCovariance ((n : ℤ)+1) ω.1 i j := by
  let t := (n : ℤ)+1
  let P := fullBiasCoupledPathLaw d
  let v (ω : SeedPath 3 × (ℕ → FullBiasCompactState d)) := biasVaryingCovariance t ω.1 i j
  have hV : Measurable[biasVaryingReturnPast t] (fun ω => biasVaryingCovariance t ω i j) := by
    rw [biasVaryingReturnPast_eq]
    simp_rw [biasVaryingCovariance_apply]
    exact (((biasVaryingVariance_measurable_past t i).sqrt).mul
      (biasVaryingVariance_measurable_past t j).sqrt).mul (biasTrueCovariance_measurable_past t i j)
  have hv : Measurable[fullBiasCoupledResidualPast d n] v :=
    hV.comp (@measurable_fst _ _ (biasVaryingReturnPast t)
      (MeasurableSpace.comap (fullBiasAuxiliaryReturnHistory d n) inferInstance))
  have hh := fullBiasCoupledPast_condSecond_protected_return d n i j
  have hInt : Integrable v P := integrable_condExp.congr hh
  have ht := condExp_condExp_of_le (μ := P)
    (f := fun ω => biasVaryingReturn t ω.1 i*biasVaryingReturn t ω.1 j)
    (fullBiasCoupledResidualPast_le d n) (fullBiasCoupledPast_le d n)
  refine ht.symm.trans ((condExp_congr_ae hh).trans ?_)
  rw [condExp_of_stronglyMeasurable ((fullBiasCoupledResidualPast_le d n).trans (fullBiasCoupledPast_le d n))
    hv.stronglyMeasurable hInt]

end
end PoetFormal.DCC
