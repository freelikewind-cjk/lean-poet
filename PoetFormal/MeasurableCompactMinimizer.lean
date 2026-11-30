import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact

/-! A measurable minimizer selection for continuous objectives on a compact
metric parameter space. Restricted minima over elementary closed balls give
measurable tests for approaching the exact set of minimizers. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace PoetFormal

noncomputable section

variable {Ω K : Type*} [MeasurableSpace Ω] [MetricSpace K]
  [CompactSpace K] [SecondCountableTopology K] [Nonempty K]

/-- The exact minimum over a compact parameter space is measurable. -/
theorem exists_measurable_compactMinimum (f : Ω → K → ℝ)
    (hc : ∀ ω, Continuous (f ω)) (hm : ∀ x, Measurable (fun ω => f ω x)) :
    ∃ m : Ω → ℝ, Measurable m ∧ ∀ ω, (∃ x, f ω x = m ω) ∧ ∀ x, m ω ≤ f ω x := by
  obtain ⟨q,hq⟩ := exists_dense_seq K
  let m (ω : Ω) := ⨅ j : ℕ, f ω (q j)
  refine ⟨m,Measurable.iInf (fun j => hm (q j)),fun ω => ?_⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set K).Nonempty) (hc ω).continuousOn
  have hle (y : K) : f ω x ≤ f ω y := hx (Set.mem_univ y)
  have hb : BddBelow (Set.range (fun j : ℕ => f ω (q j))) := ⟨f ω x, by rintro _ ⟨j,rfl⟩; exact hle _⟩
  have hs : IsClosed {y | m ω ≤ f ω y} := isClosed_le continuous_const (hc ω)
  have hr : Set.range q ⊆ {y | m ω ≤ f ω y} := by
    rintro _ ⟨j,rfl⟩
    exact ciInf_le hb j
  have hLower (y : K) : m ω ≤ f ω y :=
    closure_minimal hr hs (hq y)
  exact ⟨⟨x,le_antisymm (le_ciInf (fun j => hle (q j))) (hLower x)⟩,hLower⟩

private theorem exists_measurable_natChoice (P : ℕ → Ω → Prop)
    (hm : ∀ j, MeasurableSet {ω | P j ω}) (hp : ∀ ω, ∃ j, P j ω) :
    ∃ g : Ω → ℕ, Measurable g ∧ ∀ ω, P (g ω) ω := by
  classical
  exact ⟨fun ω => Nat.find (hp ω),measurable_find hp hm,fun ω => Nat.find_spec (hp ω)⟩

/-- A continuous, pointwise measurable objective has a measurable exact
global minimizer on a nonempty compact metric parameter space. -/
theorem exists_measurable_compactMinimizer [MeasurableSpace K] [BorelSpace K]
    (f : Ω → K → ℝ) (hc : ∀ ω, Continuous (f ω)) (hm : ∀ x, Measurable (fun ω => f ω x)) :
    ∃ g : Ω → K, Measurable g ∧ ∀ ω x, f ω (g ω) ≤ f ω x := by
  obtain ⟨m,hm₀,hMin⟩ := exists_measurable_compactMinimum f hc hm
  obtain ⟨q,hq⟩ := exists_dense_seq K
  let r (n : ℕ) : ℝ := (1/2)^n
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hsr (n : ℕ) : r (n+1) = r n/2 := by unfold r; rw [pow_succ]; ring
  let Ball (n j : ℕ) := Metric.closedBall (q j) (r n)
  have localMin (n j : ℕ) : ∃ m' : Ω → ℝ, Measurable m' ∧ ∀ ω,
      (∃ x ∈ Ball n j, f ω x = m' ω) ∧ ∀ x ∈ Ball n j, m' ω ≤ f ω x := by
    let : CompactSpace (Ball n j) := isCompact_iff_compactSpace.mp
      (isCompact_univ.of_isClosed_subset Metric.isClosed_closedBall (Set.subset_univ _))
    let : Nonempty (Ball n j) := ⟨⟨q j,Metric.mem_closedBall_self (hr n).le⟩⟩
    obtain ⟨g,hg,h⟩ := exists_measurable_compactMinimum
      (fun ω (x : Ball n j) => f ω x) (fun ω => (hc ω).comp continuous_subtype_val) (fun x => hm x)
    refine ⟨g,hg,fun ω => ?_⟩
    obtain ⟨⟨x,hx⟩,hEq⟩ := (h ω).1
    exact ⟨⟨x,hx,hEq⟩,fun x hx => (h ω).2 ⟨x,hx⟩⟩
  choose m' hm' hMin' using localMin
  let Hit (n j : ℕ) (ω : Ω) := m' n j ω = m ω
  have hHitMeas (n j : ℕ) : MeasurableSet {ω | Hit n j ω} := measurableSet_eq_fun (hm' n j) hm₀
  have hHit (n j : ℕ) (ω : Ω) : Hit n j ω ↔ ∃ x, dist x (q j) ≤ r n ∧ f ω x = m ω := by
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := (hMin' n j ω).1
      exact ⟨x,hx,he.trans h⟩
    · rintro ⟨x,hx,he⟩
      obtain ⟨y,_,hy⟩ := (hMin' n j ω).1
      exact le_antisymm (((hMin' n j ω).2 x hx).trans_eq he) (hy ▸ (hMin ω).2 y)
  let Good (n : ℕ) := {j : Ω → ℕ // Measurable j ∧ ∀ ω, Hit n (j ω) ω}
  have hInit : Nonempty (Good 0) := by
    have h (ω : Ω) : ∃ j, Hit 0 j ω := by
      obtain ⟨x,hx⟩ := (hMin ω).1
      obtain ⟨j,hj⟩ := hq.exists_dist_lt x (hr 0)
      exact ⟨j,(hHit 0 j ω).2 ⟨x,hj.le,hx⟩⟩
    obtain ⟨j,hj,hh⟩ := exists_measurable_natChoice (Hit 0) (hHitMeas 0) h
    exact ⟨⟨j,hj,hh⟩⟩
  have hStep (n : ℕ) (g : Good n) : ∃ h : Good (n+1),
      ∀ ω, dist (q (g.val ω)) (q (h.val ω)) ≤ 2*r n := by
    let P (j : ℕ) (ω : Ω) := Hit (n+1) j ω ∧ dist (q (g.val ω)) (q j) ≤ 2*r n
    have hP (j : ℕ) : MeasurableSet {ω | P j ω} :=
      (hHitMeas _ _).inter (measurableSet_le
        (((measurable_of_countable (f := q)).comp g.property.1).dist measurable_const) measurable_const)
    have h (ω : Ω) : ∃ j, P j ω := by
      obtain ⟨x,hx,he⟩ := (hHit n (g.val ω) ω).1 (g.property.2 ω)
      obtain ⟨j,hj⟩ := hq.exists_dist_lt x (hr (n+1))
      refine ⟨j,(hHit (n+1) j ω).2 ⟨x,hj.le,he⟩,?_⟩
      have htri := dist_triangle (q (g.val ω)) x (q j)
      rw [dist_comm (q (g.val ω)) x] at htri
      rw [hsr n] at hj
      linarith only [htri,hx,hj,hr n]
    obtain ⟨j,hj,hgood⟩ := exists_measurable_natChoice P hP h
    exact ⟨⟨j,hj,fun ω => (hgood ω).1⟩,fun ω => (hgood ω).2⟩
  let I : ∀ n, Good n := fun n => Nat.recOn n hInit.some (fun j z => (hStep j z).choose)
  let u (n : ℕ) (ω : Ω) := q ((I n).val ω)
  have hUm (n : ℕ) : Measurable (u n) := (measurable_of_countable (f := q)).comp (I n).property.1
  have hCau (ω : Ω) : CauchySeq (fun n => u n ω) := by
    apply cauchySeq_of_summable_dist
    have hs : Summable (fun n => 2*r n) := (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)).mul_left _
    exact hs.of_nonneg_of_le (fun _ => dist_nonneg) (fun n => (hStep n (I n)).choose_spec ω)
  choose g hg using fun ω => cauchySeq_tendsto_of_complete (hCau ω)
  refine ⟨g,measurable_of_tendsto_metrizable hUm (tendsto_pi_nhds.mpr hg),fun ω y => ?_⟩
  choose x hx hxm using fun n => (hHit n ((I n).val ω) ω).1 ((I n).property.2 ω)
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hxLim : Tendsto x atTop (𝓝 (g ω)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have huLim := tendsto_iff_dist_tendsto_zero.mp (hg ω)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by simpa using hrLim.add huLim)
    exact Eventually.of_forall fun n => (dist_triangle (x n) (u n ω) (g ω)).trans (add_le_add (hx n) le_rfl)
  have hEq : f ω (g ω) = m ω := tendsto_nhds_unique ((hc ω).continuousAt.tendsto.comp hxLim)
    ((tendsto_const_nhds (x := m ω)).congr (fun n => (hxm n).symm))
  exact hEq.trans_le ((hMin ω).2 y)

end
end PoetFormal
