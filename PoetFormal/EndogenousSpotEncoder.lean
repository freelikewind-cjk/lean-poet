import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # A Borel time function that meets compact families of price paths

The time pieces are affine copies of the standard ternary Cantor set. The
natural-number index can enumerate frequency, transaction, sign and path class.
-/

namespace PoetFormal.EndogenousSpot

open Set

noncomputable section

/-- Positively scaled and translated copies of the ternary Cantor set. -/
structure CantorPiece where
  base : ℝ
  width : ℝ
  width_pos : 0 < width

namespace CantorPiece

def affine (P : CantorPiece) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ P.width P.width_pos.ne').trans (Homeomorph.addLeft P.base)

def carrier (P : CantorPiece) : Set ℝ := P.affine '' cantorSet

def binary (P : CantorPiece) : P.carrier ≃ₜ (ℕ → Bool) :=
  (P.affine.image cantorSet).symm.trans cantorSetHomeomorphNatToBool

theorem compact (P : CantorPiece) : IsCompact P.carrier :=
  isCompact_cantorSet.image P.affine.continuous

private theorem ternaryNowhereDense : IsNowhereDense cantorSet := by
  let : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  have htd : IsTotallyDisconnected cantorSet :=
    totallyDisconnectedSpace_subtype_iff.mp inferInstance
  apply isClosed_cantorSet.isNowhereDense_iff.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hseg : Icc x (x + r / 2) ⊆ cantorSet := by
    intro y hy
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  have hle : x ≤ x + r / 2 := by linarith
  have heq := htd _ hseg isPreconnected_Icc (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  linarith

theorem nowhereDense (P : CantorPiece) : IsNowhereDense P.carrier :=
  P.affine.isEmbedding.isInducing.isNowhereDense_image ternaryNowhereDense

theorem exists_subset_open {W : Set ℝ} (hOpen : IsOpen W) (hW : W.Nonempty) :
    ∃ P : CantorPiece, P.carrier ⊆ W := by
  obtain ⟨x, hx⟩ := hW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen x hx
  refine ⟨⟨x, r / 2, by positivity⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq]
  change |x + r / 2 * z - x| < r
  obtain ⟨hz0, hz1⟩ := cantorSet_subset_unitInterval hz
  rw [show x + r / 2 * z - x = r / 2 * z by ring, abs_of_nonneg (mul_nonneg (by positivity) hz0)]
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hz1)]

private theorem exists_avoiding {W : Set ℝ} (hOpen : IsOpen W) (hW : W.Nonempty)
    {n : ℕ} (past : Fin n → CantorPiece) :
    ∃ P : CantorPiece, P.carrier ⊆ W ∧ ∀ i, Disjoint P.carrier (past i).carrier := by
  let prior := ⋃ i, (past i).carrier
  have hclosed : IsClosed prior := isClosed_iUnion_of_finite fun i => (past i).compact.isClosed
  have hsmall : IsNowhereDense prior := IsNowhereDense.iUnion fun i => (past i).nowhereDense
  obtain ⟨hco, hd⟩ := isClosed_isNowhereDense_iff_compl.mp ⟨hclosed, hsmall⟩
  obtain ⟨P, hP⟩ := exists_subset_open (hOpen.inter hco) (hd.inter_open_nonempty W hOpen hW)
  refine ⟨P, fun x hx => (hP hx).1, fun i => Set.disjoint_left.mpr ?_⟩
  intro x hx hi
  exact (hP hx).2 (mem_iUnion.mpr ⟨i, hi⟩)

private def schedule (W : ℕ → Set ℝ) (hOpen : ∀ i, IsOpen (W i))
    (hW : ∀ i, (W i).Nonempty) (n : ℕ) : CantorPiece :=
  (exists_avoiding (hOpen n) (hW n) (fun i : Fin n => schedule W hOpen hW i.val)).choose
termination_by n
decreasing_by all_goals exact Fin.isLt _

private theorem schedule_spec (W : ℕ → Set ℝ) (hOpen : ∀ i, IsOpen (W i))
    (hW : ∀ i, (W i).Nonempty) (n : ℕ) :
    (schedule W hOpen hW n).carrier ⊆ W n ∧
      ∀ i : Fin n, Disjoint (schedule W hOpen hW n).carrier (schedule W hOpen hW i.val).carrier := by
  have hs := (exists_avoiding (hOpen n) (hW n)
    (fun i : Fin n => schedule W hOpen hW i.val)).choose_spec
  simpa only [schedule.eq_1 W hOpen hW n] using hs

/-- A fresh closed nowhere dense Cantor piece can be reserved in each open window,
even when the prescribed windows coincide. -/
theorem exists_pairwise_disjoint (W : ℕ → Set ℝ) (hOpen : ∀ i, IsOpen (W i))
    (hW : ∀ i, (W i).Nonempty) :
    ∃ P : ℕ → CantorPiece, (∀ i, (P i).carrier ⊆ W i) ∧
      Pairwise (fun i j => Disjoint (P i).carrier (P j).carrier) := by
  refine ⟨schedule W hOpen hW, fun i => (schedule_spec W hOpen hW i).1, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ((schedule_spec W hOpen hW j).2 ⟨i, h⟩).symm
  · exact (schedule_spec W hOpen hW i).2 ⟨j, h⟩

end CantorPiece

/-- A compact family is continuously and surjectively parametrised by any of
the reserved time pieces. The path is the parameter, not just its value. -/
theorem exists_continuous_path_decoder {X : Type*} [MetricSpace X] (H : Set X)
    (hH : IsCompact H) (hne : H.Nonempty) (P : CantorPiece) :
    ∃ d : P.carrier → H, Continuous d ∧ Function.Surjective d := by
  let : Nonempty H := hne.coe_sort
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  obtain ⟨f, hf, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact H
  exact ⟨f ∘ P.binary, hf.comp P.binary.continuous, hsurj.comp P.binary.surjective⟩

/-- Paste functions defined on measurable, pairwise disjoint subsets of the clock.
The extension has the prescribed value zero on the complement of their union. -/
private theorem glue_time_pieces (K : ℕ → Set ℝ) (hK : ∀ i, MeasurableSet (K i))
    (hdis : Pairwise fun i j => Disjoint (K i) (K j))
    (d : ∀ i, K i → ℝ) (hd : ∀ i, Measurable (d i)) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t ∉ ⋃ i, K i, g t = 0) ∧
      (∀ i (t : K i), g t = d i t) := by
  classical
  let T := ⋃ i, K i
  have hT : MeasurableSet T := .iUnion hK
  have agree : ∀ i j x (hi : x ∈ K i) (hj : x ∈ K j), d i ⟨x, hi⟩ = d j ⟨x, hj⟩ := by
    intro i j x hi hj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact (Set.disjoint_left.mp (hdis hij) hi hj).elim
  let onUnion : T → ℝ := iUnionLift K d agree T Subset.rfl
  have hm : Measurable onUnion := measurable_iUnionLift agree Subset.rfl hK hd
  let g (t : ℝ) := if ht : t ∈ T then onUnion ⟨t, ht⟩ else 0
  refine ⟨g, hm.dite measurable_const hT, fun _ ht => dite_eq_right ht, ?_⟩
  intro i t
  have ht : (t : ℝ) ∈ T := mem_iUnion.mpr ⟨i, t.property⟩
  calc
    g t = onUnion ⟨t, ht⟩ := dite_eq_left ht
    _ = d i t := iUnionLift_of_mem (hf := agree) (T := T) (hT := Subset.rfl)
      ⟨t, ht⟩ t.property

/-- The graph is continuous on every reserved compact set. Each allowed path
has a contact there, and every value on that set is obtained from an allowed path. -/
structure EncodesPriceWindows {X : Type*} (W : ℕ → Set ℝ) (H : ℕ → Set X)
    (price : X → ℝ → ℝ) (multiplier : ℕ → ℝ) (P : ℕ → CantorPiece) (g : ℝ → ℝ) : Prop where
  inside : ∀ i, (P i).carrier ⊆ W i
  disjoint : Pairwise fun i j => Disjoint (P i).carrier (P j).carrier
  measurable : Measurable g
  continuousOn : ∀ i, ContinuousOn g (P i).carrier
  off : ∀ t ∉ ⋃ i, (P i).carrier, g t = 0
  hit : ∀ i x, x ∈ H i → ∃ t ∈ (P i).carrier, g t = multiplier i * price x t
  values : ∀ i t, t ∈ (P i).carrier → ∃ x ∈ H i, g t = multiplier i * price x t

/-- Countably many open windows, each with its own compact price family and sign,
admit one Borel graph. Windows may coincide or overlap. -/
theorem exists_price_window_encoder {X : Type*} [MetricSpace X]
    (W : ℕ → Set ℝ) (hOpen : ∀ i, IsOpen (W i)) (hW : ∀ i, (W i).Nonempty)
    (H : ℕ → Set X) (hH : ∀ i, IsCompact (H i)) (hne : ∀ i, (H i).Nonempty)
    (price : X → ℝ → ℝ) (hprice : Continuous fun z : X × ℝ => price z.1 z.2)
    (multiplier : ℕ → ℝ) :
    ∃ (P : ℕ → CantorPiece) (g : ℝ → ℝ), EncodesPriceWindows W H price multiplier P g := by
  classical
  obtain ⟨P, hinside, hdis⟩ := CantorPiece.exists_pairwise_disjoint W hOpen hW
  choose decoder hdecoder hsurj using
    fun i => exists_continuous_path_decoder (H i) (hH i) (hne i) (P i)
  let localValue (i : ℕ) (t : (P i).carrier) :=
    multiplier i * price (decoder i t : X) (t : ℝ)
  have hc (i : ℕ) : Continuous (localValue i) :=
    continuous_const.mul (hprice.comp ((continuous_subtype_val.comp (hdecoder i)).prodMk
      continuous_subtype_val))
  obtain ⟨g, hmeas, hoff, hlocal⟩ := glue_time_pieces (fun i => (P i).carrier)
    (fun i => (P i).compact.isClosed.measurableSet) hdis localValue (fun i => (hc i).measurable)
  refine ⟨P, g, hinside, hdis, hmeas, ?_, hoff, ?_, ?_⟩
  · intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hc i).congr (fun t => (hlocal i t).symm)
  · intro i x hx
    obtain ⟨t, ht⟩ := hsurj i ⟨x, hx⟩
    exact ⟨t, t.property, (hlocal i t).trans (by simp [localValue, ht])⟩
  · intro i t ht
    exact ⟨decoder i ⟨t, ht⟩, (decoder i ⟨t, ht⟩).property, hlocal i ⟨t, ht⟩⟩

/-- A uniform envelope for the signed path values carries over to all real times. -/
theorem EncodesPriceWindows.abs_le {X : Type*} {W : ℕ → Set ℝ} {H : ℕ → Set X}
    {price : X → ℝ → ℝ} {multiplier : ℕ → ℝ} {P : ℕ → CantorPiece} {g : ℝ → ℝ}
    (h : EncodesPriceWindows W H price multiplier P g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i x, x ∈ H i → ∀ t ∈ W i, |multiplier i * price x t| ≤ B) (t : ℝ) :
    |g t| ≤ B := by
  by_cases ht : t ∈ ⋃ i, (P i).carrier
  · obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    obtain ⟨x, hx, heq⟩ := h.values i t hi
    rw [heq]
    exact hb i x hx t (h.inside i hi)
  · rw [h.off t ht, abs_zero]
    exact hB

/-- Evaluate an intraday continuous price path, extending it by its endpoints
outside the trading day. On the day itself this is ordinary evaluation. -/
def intradayPrice (f : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one t)

theorem intradayPrice_of_mem (f : C(unitInterval, ℝ)) {t : ℝ} (ht : t ∈ unitInterval) :
    intradayPrice f t = f ⟨t, ht⟩ := by
  rw [intradayPrice, projIcc_of_mem zero_le_one ht]

theorem continuous_intradayPrice :
    Continuous fun z : C(unitInterval, ℝ) × ℝ => intradayPrice z.1 z.2 := by
  have hc : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  exact continuous_eval.comp (continuous_fst.prodMk (hc.comp continuous_snd))

/-- An explicit path-space instance in the uniform topology on continuous paths
on the trading day, without assuming joint continuity of evaluation. -/
theorem exists_intraday_window_encoder (W : ℕ → Set ℝ)
    (hOpen : ∀ i, IsOpen (W i)) (hW : ∀ i, (W i).Nonempty)
    (H : ℕ → Set C(unitInterval, ℝ)) (hH : ∀ i, IsCompact (H i))
    (hne : ∀ i, (H i).Nonempty) (multiplier : ℕ → ℝ) :
    ∃ (P : ℕ → CantorPiece) (g : ℝ → ℝ),
      EncodesPriceWindows W H intradayPrice multiplier P g :=
  exists_price_window_encoder W hOpen hW H hH hne intradayPrice continuous_intradayPrice multiplier

/-- Intraday paths with a fixed range and common modulus of continuity. -/
def modulusPriceFamily (lo hi : ℝ) (ω : ℝ → ℝ) : Set C(unitInterval, ℝ) :=
  {f | (∀ x, f x ∈ Icc lo hi) ∧ ∀ x y, dist (f x) (f y) ≤ ω (dist x y)}

/-- The inequalities defining the family are closed in the uniform topology.
Arzelà–Ascoli supplies compactness from the common modulus. -/
theorem isCompact_modulusPriceFamily (lo hi : ℝ) (ω : ℝ → ℝ)
    (hω : Filter.Tendsto ω (nhds 0) (nhds 0)) : IsCompact (modulusPriceFamily lo hi ω) := by
  let A := modulusPriceFamily lo hi ω
  let e := ContinuousMap.isometryEquivBoundedOfCompact unitInterval ℝ
  have hev (x : unitInterval) : Continuous (fun f : C(unitInterval, ℝ) => f x) :=
    continuous_eval_const x
  have hA : IsClosed A := by
    change IsClosed ({f : C(unitInterval, ℝ) | ∀ x, f x ∈ Icc lo hi} ∩
      {f | ∀ x y, dist (f x) (f y) ≤ ω (dist x y)})
    simp only [ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_Icc.preimage (hev x)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((hev x).dist (hev y)) continuous_const)
  apply e.toHomeomorph.isCompact_image.mp
  apply BoundedContinuousFunction.arzela_ascoli₂ (Icc lo hi) isCompact_Icc _
    (e.toHomeomorph.isClosedMap A hA)
  · intro f x hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact hg.1 x
  · apply Metric.equicontinuous_of_continuity_modulus ω hω
    intro x y i
    obtain ⟨g, hg, heq⟩ := i.property
    rw [← heq]
    exact hg.2 x y

/-- The Hölder classes used for the closed-set scan. -/
def holderPriceFamily (lo hi k α : ℝ) : Set C(unitInterval, ℝ) :=
  modulusPriceFamily lo hi (fun r => k * r ^ α)

theorem isCompact_holderPriceFamily (lo hi k : ℝ) {α : ℝ} (hα : 0 < α) :
    IsCompact (holderPriceFamily lo hi k α) := by
  apply isCompact_modulusPriceFamily
  have hc : Continuous (fun r : ℝ => k * r ^ α) :=
    continuous_const.mul (Real.continuous_rpow_const hα.le)
  simpa [Real.zero_rpow hα.ne'] using hc.tendsto (0 : ℝ)

theorem nonempty_holderPriceFamily {lo hi k : ℝ} (hlo : lo ≤ hi) (hk : 0 ≤ k) (α : ℝ) :
    (holderPriceFamily lo hi k α).Nonempty := by
  refine ⟨ContinuousMap.const _ lo, (fun _ => ⟨le_rfl, hlo⟩), ?_⟩
  intro x y
  change dist lo lo ≤ k * dist x y ^ α
  rw [dist_self]
  exact mul_nonneg hk (Real.rpow_nonneg dist_nonneg _)

/-- The window encoder for actual bounded Hölder paths on the day, including the
case of exponent one quarter. No compactness hypotheses on the classes remain. -/
theorem exists_intraday_holder_encoder (W : ℕ → Set ℝ)
    (hOpen : ∀ i, IsOpen (W i)) (hW : ∀ i, (W i).Nonempty)
    {lo hi α : ℝ} (hlo : lo ≤ hi) (hα : 0 < α) (k : ℕ → ℝ) (hk : ∀ i, 0 ≤ k i)
    (multiplier : ℕ → ℝ) :
    ∃ (P : ℕ → CantorPiece) (g : ℝ → ℝ),
      EncodesPriceWindows W (fun i => holderPriceFamily lo hi (k i) α)
        intradayPrice multiplier P g :=
  exists_intraday_window_encoder W hOpen hW _ (fun i => isCompact_holderPriceFamily lo hi (k i) hα)
    (fun i => nonempty_holderPriceFamily hlo (hk i) α) multiplier

end

end PoetFormal.EndogenousSpot
