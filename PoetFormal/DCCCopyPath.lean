import PoetFormal.DCCSignKernel
import PoetFormal.IIDSourceProcess

/-! The two-sided copy-and-reset process, as a translation-equivariant
function of its independent seeds. A successful search returns both the
sign state and how many time steps it looked back. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace PoetFormal.DCC

noncomputable section

abbrev CopySeed (N : ℕ) := ℕ × (Bool × SignState N)
abbrev SeedPath (N : ℕ) := ℤ → CopySeed N

local instance (N : ℕ) : MeasurableSpace (Option (ℕ × SignState N)) := ⊤
local instance (N : ℕ) : MeasurableSingletonClass (Option (ℕ × SignState N)) :=
  ⟨fun _ => trivial⟩

def copySign {N : ℕ} (flip : Bool) (x : SignState N) : SignState N :=
  if flip then opposite x else x

/-- At jump zero the current seed supplies a fresh state. Otherwise a
search follows the seed's backward pointer and records the total distance. -/
def traceSeeds {N : ℕ} (ω : SeedPath N) : ℕ → ℤ → Option (ℕ × SignState N)
  | 0, _ => none
  | n+1, t =>
    if (ω t).1 = 0 then some (0, (ω t).2.2)
    else (traceSeeds ω n (t - (ω t).1)).map
      (fun (d,x) => ((ω t).1 + d, copySign (ω t).2.1 x))

theorem traceSeeds_stable {N : ℕ} (ω : SeedPath N) {n m : ℕ} (hnm : n ≤ m) {t : ℤ}
    {y : ℕ × SignState N} (h : traceSeeds ω n t = some y) :
    traceSeeds ω m t = some y := by
  induction n generalizing m t y with
  | zero => simp [traceSeeds] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hle : n ≤ m := by omega
      by_cases hz : (ω t).1 = 0
      · simpa only [traceSeeds, hz, ite_true] using h
      · simp only [traceSeeds, hz, ite_false] at h ⊢
        cases he : traceSeeds ω n (t - (ω t).1) with
        | none => simp [he] at h
        | some u =>
          rw [ih hle he]
          simpa [he] using h

/-- A successful reconstruction reads only the interval it reports. -/
theorem traceSeeds_agrees_of_window {N : ℕ} (ω ξ : SeedPath N) {n : ℕ}
    {t : ℤ} {d : ℕ} {u : SignState N}
    (hs : traceSeeds ω n t = some (d,u))
    (hw : ∀ s : ℤ, t - d ≤ s → s ≤ t → ω s = ξ s) :
    traceSeeds ξ n t = some (d,u) := by
  induction n generalizing t d u with
  | zero => simp [traceSeeds] at hs
  | succ n ih =>
    have ht : ω t = ξ t := hw t (by omega) le_rfl
    rw [traceSeeds, ← ht]
    by_cases hz : (ω t).1 = 0
    · simpa only [traceSeeds, hz, ite_true] using hs
    · simp only [traceSeeds, hz, ite_false] at hs ⊢
      cases he : traceSeeds ω n (t - (ω t).1) with
      | none => simp [he] at hs
      | some v =>
        obtain ⟨q,x⟩ := v
        have hd : d = (ω t).1 + q := by
          simpa [he, eq_comm] using congrArg (fun a => (a.getD (0, u)).1) hs
        have hs' : traceSeeds ξ n (t - (ω t).1) = some (q,x) := by
          apply ih he
          intro s hl hu
          apply hw s <;> omega
        simpa only [hs'] using (by simpa only [he] using hs)

theorem traceSeeds_eq_of_past {N : ℕ} (ω ξ : SeedPath N) (n : ℕ) (t : ℤ)
    (h : ∀ s : ℤ, s ≤ t → ω s = ξ s) :
    traceSeeds ω n t = traceSeeds ξ n t := by
  cases hω : traceSeeds ω n t with
  | none =>
    cases hξ : traceSeeds ξ n t with
    | none => rfl
    | some y =>
      obtain ⟨d,u⟩ := y
      have contra := traceSeeds_agrees_of_window ξ ω hξ (fun s _ hs => (h s hs).symm)
      simp [hω] at contra
  | some y =>
    obtain ⟨d,u⟩ := y
    exact (traceSeeds_agrees_of_window ω ξ hω (fun s _ hs => h s hs)).symm

theorem traceSeeds_shift {N : ℕ} (ω : SeedPath N) (n : ℕ) (t k : ℤ) :
    traceSeeds (fun s => ω (s+k)) n t = traceSeeds ω n (t+k) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [traceSeeds, ih]
    have hx : (t - ((ω (t+k)).1 : ℤ)) + k = (t+k) - (ω (t+k)).1 := by omega
    rw [hx]

private def terminates {N : ℕ} (ω : SeedPath N) (t : ℤ) : Prop :=
  ∃ n, (traceSeeds ω n t).isSome

/-- A path with no reset at any finite depth is assigned the constant false
state. Later probability lemmas show that this convention is on a null event. -/
def copyPath {N : ℕ} (t : ℤ) (ω : SeedPath N) : SignState N := by
  classical
  exact if h : terminates ω t then
    ((traceSeeds ω (Nat.find h) t).getD (0, fun _ => false)).2 else fun _ => false

theorem copyPath_eq_of_trace {N : ℕ} (ω : SeedPath N) {n : ℕ} {t : ℤ} {d : ℕ}
    {x : SignState N} (h : traceSeeds ω n t = some (d,x)) : copyPath t ω = x := by
  classical
  have hterm : terminates ω t := ⟨n, by simp [h]⟩
  have hmin : Nat.find hterm ≤ n := Nat.find_min' hterm (by simp [h])
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hterm)
  have h' := traceSeeds_stable ω hmin hu
  rw [h] at h'
  simp only [Option.some.injEq] at h'
  subst u
  simp [copyPath, hterm, hu]

theorem copyPath_eq_of_past {N : ℕ} (ω ξ : SeedPath N) (t : ℤ)
    (h : ∀ s : ℤ, s ≤ t → ω s = ξ s) : copyPath t ω = copyPath t ξ := by
  classical
  by_cases ht : terminates ω t
  · obtain ⟨n, hn⟩ := ht
    obtain ⟨⟨d,x⟩, he⟩ := Option.isSome_iff_exists.mp hn
    have he' := (traceSeeds_eq_of_past ω ξ n t h).symm.trans he
    rw [copyPath_eq_of_trace ω he, copyPath_eq_of_trace ξ he']
  · have ht' : ¬ terminates ξ t := by
      rintro ⟨n, hn⟩
      exact ht ⟨n, (traceSeeds_eq_of_past ω ξ n t h).symm ▸ hn⟩
    simp [copyPath, ht, ht']

theorem copyPath_shift {N : ℕ} (ω : SeedPath N) (t k : ℤ) :
    copyPath t (fun s => ω (s+k)) = copyPath (t+k) ω := by
  classical
  by_cases h : terminates ω (t+k)
  · obtain ⟨n,hn⟩ := h
    obtain ⟨⟨d,u⟩,he⟩ := Option.isSome_iff_exists.mp hn
    exact (copyPath_eq_of_trace _ ((traceSeeds_shift ω n t k).trans he)).trans
      (copyPath_eq_of_trace _ he).symm
  · have h' : ¬ terminates (fun s : ℤ => ω (s+k)) t := by
      simpa only [terminates, traceSeeds_shift] using h
    simp [copyPath, h, h']

theorem traceSeeds_measurable_from {N : ℕ} {m : MeasurableSpace (SeedPath N)}
    (n : ℕ) (t : ℤ) (hm : ∀ s ≤ t, Measurable[m] (fun ω : SeedPath N => ω s)) :
    Measurable[m] (fun ω : SeedPath N => traceSeeds ω n t) := by
  induction n generalizing t with
  | zero => exact measurable_const
  | succ n ih =>
    let branch (j : ℕ) (ω : SeedPath N) : Option (ℕ × SignState N) :=
      if j = 0 then some (0, (ω t).2.2)
      else (traceSeeds ω n (t-j)).map (fun (d,x) => (j+d, copySign (ω t).2.1 x))
    have hbranch (j : ℕ) : Measurable (branch j) := by
      by_cases hz : j = 0
      · have hmap : Measurable (fun x : SignState N => (some (0,x) : Option (ℕ × SignState N))) :=
          measurable_of_countable _
        simpa only [branch, hz, ite_true, Function.comp_def] using hmap.comp (hm t le_rfl).snd.snd
      · have hmap : Measurable (fun v : Bool × Option (ℕ × SignState N) =>
            v.2.map (fun (d,x) => (j+d, copySign v.1 x))) := measurable_of_countable _
        simpa only [branch, hz, ite_false, Function.comp_def] using
          hmap.comp ((hm t le_rfl).snd.fst.prodMk
            (ih (t-j) (fun s hs => hm s (by omega))))
    apply measurable_to_countable'
    intro y
    have hpre : (fun ω : SeedPath N => traceSeeds ω (n+1) t) ⁻¹' {y} =
        ⋃ j : ℕ, ((fun ω : SeedPath N => (ω t).1) ⁻¹' {j}) ∩ (branch j ⁻¹' {y}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨(ω t).1, rfl, by simpa only [branch, traceSeeds] using h⟩
      · rintro ⟨j, hj, hy⟩
        simpa only [branch, traceSeeds, hj] using hy
    rw [hpre]
    exact MeasurableSet.iUnion fun j => ((hm t le_rfl).fst (measurableSet_singleton j)).inter
      (hbranch j (measurableSet_singleton y))

theorem traceSeeds_measurable {N : ℕ} (n : ℕ) (t : ℤ) :
    Measurable (fun ω : SeedPath N => traceSeeds ω n t) :=
  traceSeeds_measurable_from n t (fun s _ => measurable_pi_apply s)

theorem copyPath_measurable_from {N : ℕ} {m : MeasurableSpace (SeedPath N)} (t : ℤ)
    (hm : ∀ s ≤ t, Measurable[m] (fun ω : SeedPath N => ω s)) :
    Measurable[m] (copyPath (N := N) t) := by
  classical
  apply measurable_to_countable'
  intro u
  let hits : Set (SeedPath N) :=
    ⋃ n : ℕ, ⋃ d : ℕ, (fun ω : SeedPath N => traceSeeds ω n t) ⁻¹' {some (d,u)}
  let miss : Set (SeedPath N) := ⋂ n : ℕ, (fun ω : SeedPath N => traceSeeds ω n t) ⁻¹' {none}
  have hhit : MeasurableSet[m] hits := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun d =>
    traceSeeds_measurable_from n t hm (measurableSet_singleton (some (d,u)))
  have hmiss : MeasurableSet[m] miss := MeasurableSet.iInter fun n =>
    traceSeeds_measurable_from n t hm (measurableSet_singleton none)
  have hp : copyPath t ⁻¹' {u} = hits ∪ (if u = (fun _ => false) then miss else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, hits, miss, Set.mem_iUnion]
    by_cases h : terminates ω t
    · obtain ⟨n,hn⟩ := h
      obtain ⟨⟨d,x⟩,he⟩ := Option.isSome_iff_exists.mp hn
      constructor
      · intro hu
        have hxu : x = u := (copyPath_eq_of_trace _ he).symm.trans hu
        exact Or.inl ⟨n,d,by simpa [hxu] using he⟩
      · rintro (⟨m,q,hm⟩ | hm)
        · exact copyPath_eq_of_trace _ hm
        · split at hm
          · simp [Set.mem_iInter, Set.mem_preimage] at hm
            exact False.elim (by simpa [he] using hm n)
          · exact False.elim hm
    · have hn (n : ℕ) : traceSeeds ω n t = none := by
        cases he : traceSeeds ω n t with
        | none => rfl
        | some x => exact False.elim (h ⟨n, by simp [he]⟩)
      rw [show copyPath t ω = (fun _ => false) from by simp [copyPath, h]]
      simp [hn, eq_comm]
  rw [hp]
  exact hhit.union (by split <;> simp [hmiss])

theorem copyPath_measurable {N : ℕ} (t : ℤ) :
    Measurable (copyPath (N := N) t) :=
  copyPath_measurable_from t (fun s _ => measurable_pi_apply s)

/-- All finite-dimensional laws are shift invariant on an iid seed space. -/
theorem copyPath_stationary {N : ℕ} (ν : Measure (CopySeed N)) [IsProbabilityMeasure ν] :
    Mixing.IsStrictlyStationary (copyPath (N := N)) (IIDSourceProcess.law ν) := by
  intro n t k
  have hm := congrArg (Measure.map (fun (ω : SeedPath N) (i : Fin n) => copyPath (t i) ω))
    (IIDSourceProcess.shift_law ν k)
  have hf : Measurable (fun (ω : SeedPath N) (i : Fin n) => copyPath (t i) ω) :=
    Measurable.of_eval fun i => copyPath_measurable (t i)
  have hs : Measurable (fun (ω : SeedPath N) j => ω (j+k)) := by fun_prop
  simpa only [Measure.map_map hf hs, Function.comp_def, copyPath_shift] using hm

/-- Measurable failure event for the depth-limited reconstruction. -/
def traceMiss {N : ℕ} (n : ℕ) (t : ℤ) : Set (SeedPath N) :=
  (fun ω : SeedPath N => traceSeeds ω n t) ⁻¹' {none}

private theorem eval_measurable_past {N : ℕ} (t s : ℤ) (hs : s ≤ t) :
    Measurable[Mixing.pastSigma (fun r (ω : SeedPath N) => ω r) t]
      (fun ω : SeedPath N => ω s) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le s (le_iSup_of_le (show s ∈ Set.Iic t from hs) le_rfl)

theorem copyPath_measurable_past {N : ℕ} (t s : ℤ) (hs : s ≤ t) :
    Measurable[Mixing.pastSigma (fun r (ω : SeedPath N) => ω r) t] (copyPath (N := N) s) :=
  copyPath_measurable_from s (fun r hr => eval_measurable_past t r (hr.trans hs))

theorem traceMiss_measurable_past {N : ℕ} (n : ℕ) (t : ℤ) :
    MeasurableSet[Mixing.pastSigma (fun r (ω : SeedPath N) => ω r) t]
      (traceMiss n t) :=
  traceSeeds_measurable_from n t (eval_measurable_past t) (measurableSet_singleton none)

def jumpAtom (N k : ℕ) : Set (CopySeed N) := {s | s.1 = k+1}
def continueEvent (N : ℕ) : Set (CopySeed N) := {s | 0 < s.1}

theorem jumpAtom_measurable (N k : ℕ) : MeasurableSet (jumpAtom N k) :=
  measurable_fst (measurableSet_singleton (k+1))

theorem traceMiss_succ {N : ℕ} (n : ℕ) (t : ℤ) :
    traceMiss (n+1) t =
      ⋃ k : ℕ, ((fun ω : SeedPath N => ω t) ⁻¹' jumpAtom N k) ∩
        traceMiss n (t - (k+1 : ℕ)) := by
  ext ω
  simp only [traceMiss, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_inter_iff, jumpAtom, Set.mem_ofPred_eq]
  cases hj : (ω t).1 with
  | zero => simp [traceSeeds, hj]
  | succ k => simp [traceSeeds, hj]

private theorem jumpMass_sum {N : ℕ} (ν : Measure (CopySeed N)) :
    (∑' k, ν (jumpAtom N k)) = ν (continueEvent N) := by
  have hu : (⋃ k : ℕ, jumpAtom N k) = continueEvent N := by
    ext s
    simp only [Set.mem_iUnion, jumpAtom, continueEvent, Set.mem_ofPred_eq]
    cases h : s.1 <;> simp
  rw [← hu]
  symm
  apply measure_iUnion
  · intro i j hij
    change Disjoint (jumpAtom N i) (jumpAtom N j)
    rw [Set.disjoint_left]
    intro s hi hj
    exact hij (by simpa [jumpAtom] using hi.symm.trans hj)
  · exact jumpAtom_measurable N

theorem eval_indep_past {N : ℕ} (ν : Measure (CopySeed N)) [IsProbabilityMeasure ν]
    (t u : ℤ) (htu : u < t) :
    Indep (MeasurableSpace.comap (fun ω : SeedPath N => ω t) inferInstance)
      (Mixing.pastSigma (fun s (ω : SeedPath N) => ω s) u) (IIDSourceProcess.law ν) := by
  have hs : Disjoint ({t} : Set ℤ) (Set.Iic u) := by
    simp [not_le.mpr htu]
  have hi := indep_iSup_of_disjoint (fun s : ℤ =>
    (measurable_pi_apply (X := fun _ : ℤ => CopySeed N) s).comap_le)
      (IIDSourceProcess.independent ν) hs
  simpa only [iSup_singleton, Mixing.pastSigma] using hi

private theorem jump_and_traceMiss_measure {N : ℕ} (ν : Measure (CopySeed N))
    [IsProbabilityMeasure ν] (n k : ℕ) (t : ℤ) :
    IIDSourceProcess.law ν (((fun ω : SeedPath N => ω t) ⁻¹' jumpAtom N k) ∩
        traceMiss n (t - (k+1 : ℕ))) =
      ν (jumpAtom N k) * IIDSourceProcess.law ν (traceMiss n (t - (k+1 : ℕ))) := by
  let u : ℤ := t - (k+1 : ℕ)
  have hu : u < t := by dsimp [u]; omega
  have he := eval_indep_past ν t u hu
  have hA : MeasurableSet[MeasurableSpace.comap (fun ω : SeedPath N => ω t) inferInstance]
      ((fun ω : SeedPath N => ω t) ⁻¹' jumpAtom N k) :=
    ⟨_, jumpAtom_measurable N k, rfl⟩
  have hB := traceMiss_measurable_past (N := N) n u
  have hm : IIDSourceProcess.law ν ((fun ω : SeedPath N => ω t) ⁻¹' jumpAtom N k) =
      ν (jumpAtom N k) := by
    rw [← Measure.map_apply (measurable_pi_apply t) (jumpAtom_measurable N k),
      IIDSourceProcess.eval_law]
  rw [(he.indepSet_of_measurableSet hA hB).measure_inter_eq_mul, hm]

/-- An adaptive backward read encounters fresh seeds at each step. The
probability of N consecutive misses decays geometrically in the depth. -/
theorem traceMiss_measure_le {N : ℕ} (ν : Measure (CopySeed N)) [IsProbabilityMeasure ν]
    (n : ℕ) (t : ℤ) :
    IIDSourceProcess.law ν (traceMiss n t) ≤ (ν (continueEvent N))^n := by
  induction n generalizing t with
  | zero => simp [traceMiss, traceSeeds]
  | succ n ih =>
    rw [traceMiss_succ]
    apply (measure_iUnion_le _).trans
    calc
      _ ≤ ∑' k, ν (jumpAtom N k) * (ν (continueEvent N))^n := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [jump_and_traceMiss_measure]
        gcongr
        exact ih _
      _ = _ := by rw [ENNReal.tsum_mul_right, jumpMass_sum, pow_succ']

theorem traceSeeds_hits_ae {N : ℕ} (ν : Measure (CopySeed N)) [IsProbabilityMeasure ν]
    (hp : ν (continueEvent N) < 1) :
    ∀ᵐ ω ∂IIDSourceProcess.law ν, ∀ t : ℤ, ∃ n d u, traceSeeds ω n t = some (d,u) := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  apply le_antisymm _ bot_le
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) fun n => ?_
  apply (measure_mono (t := traceMiss (N := N) n t) ?_).trans (traceMiss_measure_le ν n t)
  intro ω hω
  change traceSeeds ω n t = none
  cases h : traceSeeds ω n t with
  | none => rfl
  | some y =>
    obtain ⟨d,u⟩ := y
    exact False.elim (hω ⟨n,d,u,h⟩)

theorem copyPath_recursion {N : ℕ} (ω : SeedPath N)
    (h : ∀ t : ℤ, ∃ n d u, traceSeeds ω n t = some (d,u)) (t : ℤ) :
    copyPath t ω = if (ω t).1 = 0 then (ω t).2.2 else
      copySign (ω t).2.1 (copyPath (t - (ω t).1) ω) := by
  by_cases hz : (ω t).1 = 0
  · simp only [hz, ite_true]
    exact copyPath_eq_of_trace ω (show traceSeeds ω 1 t = some (0,(ω t).2.2) by
      simp [traceSeeds, hz])
  · simp only [hz, ite_false]
    obtain ⟨n,d,u,hu⟩ := h (t - (ω t).1)
    rw [copyPath_eq_of_trace ω hu]
    apply copyPath_eq_of_trace (n := n+1) (d := (ω t).1+d)
    simp [traceSeeds, hz, hu]

/-- A depth-n search confined to jumps of length at most L looks back no
farther than n L time steps. Only that time window is needed for the premise. -/
theorem traceSeeds_span_le {N : ℕ} (ω : SeedPath N) {n L d : ℕ}
    {t : ℤ} {x : SignState N} (hs : traceSeeds ω n t = some (d,x))
    (hj : ∀ s : ℤ, t - ((n*L : ℕ) : ℤ) ≤ s → s ≤ t → (ω s).1 ≤ L) :
    d ≤ n*L := by
  induction n generalizing t d x with
  | zero => simp [traceSeeds] at hs
  | succ n ih =>
    by_cases hz : (ω t).1 = 0
    · have hd : d = 0 := by
        simpa [traceSeeds, hz, eq_comm] using congrArg (fun v => (v.getD (0,x)).1) hs
      simp [hd]
    · have hL : (ω t).1 ≤ L := hj t (by omega) le_rfl
      simp only [traceSeeds, hz, ite_false] at hs
      cases ht : traceSeeds ω n (t - (ω t).1) with
      | none => simp [ht] at hs
      | some y =>
        obtain ⟨q,u⟩ := y
        have hd : d = (ω t).1 + q := by
          simpa [ht, eq_comm] using congrArg (fun v => (v.getD (0,x)).1) hs
        have hq : q ≤ n * L := by
          apply ih ht
          intro s hls hus
          apply hj s
          · simp only [Nat.succ_mul, Nat.cast_add]
            omega
          · omega
        rw [hd, Nat.succ_mul]
        omega

/-- The two-sided seed path with a fixed initialization before the cutoff. -/
def restartBefore {N : ℕ} (t₀ : ℤ) (base : CopySeed N) (ω : SeedPath N) : SeedPath N :=
  fun t => if t₀ ≤ t then ω t else base

theorem restartBefore_measurable {N : ℕ} (t₀ : ℤ) (base : CopySeed N) :
    Measurable (restartBefore t₀ base) := by
  apply Measurable.of_eval
  intro t
  by_cases h : t₀ ≤ t
  · simpa [restartBefore, h] using measurable_pi_apply (X := fun _ : ℤ => CopySeed N) t
  · simp [restartBefore, h]

def longJumpInWindow {N : ℕ} (n L : ℕ) (t : ℤ) : Set (SeedPath N) :=
  ⋃ k : Fin (n*L+1), {ω | L < (ω (t - (k.val : ℤ))).1}

theorem restartBefore_agrees_of_no_miss {N : ℕ} {n L : ℕ} {t₀ t : ℤ}
    (ht : t₀ ≤ t - ((n*L : ℕ) : ℤ)) (base : CopySeed N) (ω : SeedPath N)
    (hm : ω ∉ traceMiss n t) (hj : ω ∉ longJumpInWindow n L t) :
    copyPath t (restartBefore t₀ base ω) = copyPath t ω := by
  have hbound : ∀ s : ℤ, t - ((n*L : ℕ) : ℤ) ≤ s → s ≤ t → (ω s).1 ≤ L := by
    intro s hls hst
    by_contra! h
    have hs : t-s = ((t-s).toNat : ℤ) := by omega
    let k : Fin (n*L+1) := ⟨(t-s).toNat, by omega⟩
    apply hj
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change L < (ω (t - ((t-s).toNat : ℤ))).1
    rwa [← hs, show t - (t - s) = s by omega]
  cases hh : traceSeeds ω n t with
  | none => exact False.elim (hm hh)
  | some y =>
    obtain ⟨d,x⟩ := y
    have hd := traceSeeds_span_le ω hh hbound
    have he := traceSeeds_agrees_of_window ω (restartBefore t₀ base ω) hh
      (fun s hl _ => by simp [restartBefore, show t₀ ≤ s by omega])
    rw [copyPath_eq_of_trace _ he, copyPath_eq_of_trace _ hh]

theorem restartBefore_disagreement_le {N : ℕ} (ν : Measure (CopySeed N)) [IsProbabilityMeasure ν]
    {n L : ℕ} {t₀ t : ℤ}
    (ht : t₀ ≤ t - ((n*L : ℕ) : ℤ)) (base : CopySeed N) :
    IIDSourceProcess.law ν {ω | copyPath t (restartBefore t₀ base ω) ≠ copyPath t ω} ≤
      (ν (continueEvent N))^n + (n*L+1 : ℕ) * ν {z | L < z.1} := by
  have hsub : {ω | copyPath t (restartBefore t₀ base ω) ≠ copyPath t ω} ⊆
      traceMiss n t ∪ longJumpInWindow n L t := by
    intro ω hω
    by_contra! h
    have hm : ω ∉ traceMiss n t := fun hi => h (Or.inl hi)
    have hj : ω ∉ longJumpInWindow n L t := fun hi => h (Or.inr hi)
    exact hω (restartBefore_agrees_of_no_miss ht base ω hm hj)
  have hlong : IIDSourceProcess.law ν (longJumpInWindow (N := N) n L t) ≤
      (n*L+1 : ℕ) * ν {z | L < z.1} := by
    unfold longJumpInWindow
    apply (measure_iUnion_fintype_le _ _).trans
    have hm : MeasurableSet {z : CopySeed N | L < z.1} :=
      measurable_fst ((Set.to_countable {k : ℕ | L < k}).measurableSet)
    have hmass (k : Fin (n*L+1)) :
        IIDSourceProcess.law ν {ω | L < (ω (t - (k.val : ℤ))).1} = ν {z | L < z.1} := by
      let u : ℤ := t - (k.val : ℤ)
      change IIDSourceProcess.law ν ((fun ω : SeedPath N => ω u) ⁻¹'
        {z : CopySeed N | L < z.1}) = _
      have he : Measurable (fun ω : SeedPath N => ω u) := measurable_pi_apply u
      rw [← Measure.map_apply he hm, IIDSourceProcess.eval_law]
    simp [hmass]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (traceMiss_measure_le ν n t) hlong))

/-- The probability of a disagreement under a coupling bounds the gap
between the probabilities of any given measurable event. -/
theorem mapped_event_gap_le_disagreement {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → E}
    (hf : Measurable f) (hg : Measurable g) {A : Set E} (hA : MeasurableSet A) :
    |(μ.map f).real A - (μ.map g).real A| ≤ μ.real {ω | f ω ≠ g ω} := by
  let D : Set Ω := {ω | f ω ≠ g ω}
  have hfg : f ⁻¹' A ⊆ g ⁻¹' A ∪ D := by
    intro ω hω
    by_cases he : f ω = g ω
    · exact Or.inl (show g ω ∈ A from he ▸ hω)
    · exact Or.inr he
  have hgf : g ⁻¹' A ⊆ f ⁻¹' A ∪ D := by
    intro ω hω
    by_cases he : f ω = g ω
    · exact Or.inl (show f ω ∈ A from he.symm ▸ hω)
    · exact Or.inr he
  have h₁ := (measureReal_mono (μ := μ) hfg).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := μ) hgf).trans (measureReal_union_le _ _)
  have hmap₁ : (μ.map f).real A = μ.real (f ⁻¹' A) := by
    rw [measureReal_def, Measure.map_apply hf hA, measureReal_def]
  have hmap₂ : (μ.map g).real A = μ.real (g ⁻¹' A) := by
    rw [measureReal_def, Measure.map_apply hg hA, measureReal_def]
  rw [hmap₁, hmap₂, abs_le]
  constructor <;> linarith

end

end PoetFormal.DCC
