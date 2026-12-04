import PoetFormal.EndogenousSpotEncoder
import PoetFormal.EndogenousSpotHitting
import PoetFormal.EndogenousSpotAttempts

/-! # A single Borel encoder and an adapted sampling schedule

For any countable list of open time windows, two signs and a compact exhaustion
of the possible price paths, construct the graph and the real sampling times
together. No hitting times or measurable choices of paths are assumed.
-/

open Set MeasureTheory
open PoetFormal.EndogenousSpot PoetFormal.EndogenousSpotHitting PoetFormal.EndogenousSpotClock

namespace PoetFormal.EndogenousSpotSampling

noncomputable section

def signValue : Bool → ℝ
  | true => 1
  | false => -1

def knownSign {Ω : Type*} (S : Set Ω) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ S then 1 else -1

@[simp] theorem knownSign_of_mem {Ω : Type*} {S : Set Ω} {ω : Ω} (h : ω ∈ S) :
    knownSign S ω = 1 := by simp [knownSign, h]

@[simp] theorem knownSign_of_notMem {Ω : Type*} {S : Set Ω} {ω : Ω} (h : ω ∉ S) :
    knownSign S ω = -1 := by simp [knownSign, h]

private def code : (ℕ × Bool × ℕ) ≃ ℕ :=
  letI := Denumerable.ofEncodableOfInfinite (ℕ × Bool × ℕ)
  Denumerable.eqv _

private def edge (a b : ℝ) (k : ℕ) : ℝ := b - (b - a) / ((k : ℝ) + 1)

private theorem edge_strict {a b : ℝ} (hab : a < b) : StrictMono (edge a b) := by
  intro k l hkl
  unfold edge
  exact sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.mpr hab) (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hkl 1)) b

private theorem edge_lt_right {a b : ℝ} (hab : a < b) (k : ℕ) : edge a b k < b :=
  sub_lt_self _ (div_pos (sub_pos.mpr hab) (by positivity))

private def compactAttempt {Ω : Type*} (P : CantorPiece) (g : ℝ → ℝ)
    (Z : ℝ → Ω → ℝ) : Ω → WithTop ℝ :=
  firstHit P.carrier (fun t => g t) Z

private theorem attempt_success {Ω : Type*} {P : CantorPiece} {g : ℝ → ℝ}
    {Z : ℝ → Ω → ℝ} (hg : ContinuousOn g P.carrier)
    (hZ : ∀ ω, Continuous fun t => Z t ω) {ω : Ω}
    (h : compactAttempt P g Z ω ≠ ⊤) :
    ∃ t ∈ P.carrier, compactAttempt P g Z ω = ↑t ∧ g t = Z t ω := by
  classical
  have hex : ∃ t : P.carrier, Z t ω = g t := by
    by_contra no
    exact h (firstHit_eq_top_of_no_hit no)
  obtain ⟨t, he, ht, _⟩ :=
    firstHit_attained P.compact (continuousOn_iff_continuous_domRestrict.mp hg) hZ hex
  exact ⟨t, t.property, ht, he.symm⟩

private def realCapped (T : WithTop ℝ) (b : ℝ) : ℝ :=
  (min T ↑b).untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))

private theorem coe_realCapped (T : WithTop ℝ) (b : ℝ) :
    (↑(realCapped T b) : WithTop ℝ) = min T ↑b := WithTop.coe_untop _ _

/-- Assemble ordered compact attempts for one price process and one window.
The first known-sign selection happens later, in the simultaneous theorem. -/
private theorem oneBranch {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {Z : ℝ → Ω → ℝ} (hZ : Adapted ℱ Z) (hcZ : ∀ ω, Continuous fun t => Z t ω)
    (P : ℕ → CantorPiece) (g : ℝ → ℝ) (hc : ∀ k, ContinuousOn g (P k).carrier)
    {a b : ℝ} (hab : a < b)
    (inside : ∀ k, (P k).carrier ⊆ Ioo (edge a b k) (edge a b (k+1))) :
    ∃ T : Ω → ℝ, IsStoppingTime ℱ (fun ω => ↑(T ω)) ∧
      (∀ ω, T ω ∈ Icc a b) ∧
      (∀ ω, (∃ k, ∃ t ∈ (P k).carrier, g t = Z t ω) → g (T ω) = Z (T ω) ω) := by
  classical
  let A (k : ℕ) := compactAttempt (P k) g Z
  have ht (k : ℕ) : IsStoppingTime ℱ (A k) :=
    isStoppingTime_firstHit (P k).compact (continuousOn_iff_continuous_domRestrict.mp (hc k)) hZ hcZ
  have ordered (ω : Ω) (k l : ℕ) (hkl : k ≤ l) (hk : A k ω ≠ ⊤) (hl : A l ω ≠ ⊤) :
      A k ω ≤ A l ω := by
    rcases eq_or_lt_of_le hkl with rfl | h
    · exact le_rfl
    obtain ⟨x, hx, ex, _⟩ := attempt_success (hc k) hcZ hk
    obtain ⟨y, hy, ey, _⟩ := attempt_success (hc l) hcZ hl
    change compactAttempt (P k) g Z ω ≤ compactAttempt (P l) g Z ω
    rw [ex, ey, WithTop.coe_le_coe]
    exact (inside k hx).2.le.trans (((edge_strict hab).monotone h).trans (inside l hy).1.le)
  let T := firstSuccessful A
  have htT : IsStoppingTime ℱ T := firstSuccessful_isStoppingTime ℱ A ht ordered
  refine ⟨fun ω => realCapped (T ω) b, ?_, ?_, ?_⟩
  · simp only [coe_realCapped]
    exact htT.min_const b
  · intro ω
    have lower : (↑a : WithTop ℝ) ≤ T ω := by
      by_cases hx : ∃ k, A k ω ≠ ⊤
      · obtain ⟨k, he, hk⟩ := firstSuccessful_attained A ω hx
        obtain ⟨x, hxc, hxt, _⟩ := attempt_success (hc k) hcZ hk
        change (↑a : WithTop ℝ) ≤ firstSuccessful A ω
        rw [he]
        change (↑a : WithTop ℝ) ≤ compactAttempt (P k) g Z ω
        rw [hxt, WithTop.coe_le_coe]
        have h0 : edge a b 0 = a := by simp [edge]
        exact (h0 ▸ (edge_strict hab).monotone (Nat.zero_le k)).trans (inside k hxc).1.le
      · simp [T, firstSuccessful, hx]
    constructor
    · apply WithTop.coe_le_coe.mp
      rw [coe_realCapped]
      exact le_min lower (WithTop.coe_le_coe.mpr hab.le)
    · apply WithTop.coe_le_coe.mp
      rw [coe_realCapped]
      exact min_le_right _ _
  · intro ω ⟨k, x, hx, he⟩
    have hits : ∃ s : (P k).carrier, Z s ω = g s := ⟨⟨x,hx⟩, he.symm⟩
    obtain ⟨s, _, hs, _⟩ := firstHit_attained (P k).compact
      (continuousOn_iff_continuous_domRestrict.mp (hc k)) hcZ hits
    have hsome : ∃ k, A k ω ≠ ⊤ := by
      refine ⟨k, ?_⟩
      change firstHit (P k).carrier ((P k).carrier.domRestrict g) Z ω ≠ ⊤
      rw [hs]
      exact WithTop.coe_ne_top
    obtain ⟨l, hel, hl⟩ := firstSuccessful_attained A ω hsome
    obtain ⟨y, hy, hey, heyZ⟩ := attempt_success (hc l) hcZ hl
    have hTy : T ω = ↑y := hel.trans hey
    have hyb := (inside l hy).2.trans (edge_lt_right hab (l+1))
    have hreal : realCapped (T ω) b = y := WithTop.coe_injective (by
      rw [coe_realCapped, hTy, min_eq_left (WithTop.coe_le_coe.mpr hyb.le)])
    simpa [hreal] using heyZ

/-- Simultaneously construct a single bounded Borel encoder and real stopping
times in each prescribed window. Jobs are indexed by naturals, so they may
enumerate all pairs of sampling frequency and transaction index. The path
class hypothesis is about the law of the paths and contains no clocks. -/
theorem exists_encoded_stopping_schedule
    {Ω X : Type*} [m : MeasurableSpace Ω] [MetricSpace X]
    (μ : Measure Ω) (ℱ : Filtration ℝ m) (path : Ω → X)
    (price : X → ℝ → ℝ) (hcprice : Continuous (fun z : X × ℝ => price z.1 z.2))
    (hadapt : Adapted ℱ (fun t ω => price (path ω) t))
    (H : ℕ → Set X) (hH : ∀ k, IsCompact (H k)) (hne : ∀ k, (H k).Nonempty)
    (hclasses : ∀ᵐ ω ∂μ, ∃ k, path ω ∈ H k)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ k x, x ∈ H k → ∀ t, |price x t| ≤ B)
    (a b : ℕ → ℝ) (hab : ∀ j, a j < b j)
    (S : ℕ → Set Ω) (hS : ∀ j, MeasurableSet[ℱ (a j)] (S j)) :
    ∃ (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ), Measurable g ∧ (∀ t, |g t| ≤ B) ∧
      (∀ j, IsStoppingTime ℱ (fun ω => ↑(τ j ω))) ∧
      (∀ j ω, τ j ω ∈ Ioo (a j) (b j)) ∧
      ∀ᵐ ω ∂μ, ∀ j, g (τ j ω) * knownSign (S j) ω = price (path ω) (τ j ω) := by
  classical
  let lo (j : ℕ) := (2*a j + b j)/3
  let hi (j : ℕ) := (a j + 2*b j)/3
  have hlo (j : ℕ) : a j < lo j := by dsimp [lo]; linarith [hab j]
  have hm (j : ℕ) : lo j < hi j := by dsimp [lo, hi]; linarith [hab j]
  have hhi (j : ℕ) : hi j < b j := by dsimp [hi]; linarith [hab j]
  let W (i : ℕ) :=
    let e := code.symm i
    Ioo (edge (lo e.1) (hi e.1) e.2.2) (edge (lo e.1) (hi e.1) (e.2.2+1))
  let H' (i : ℕ) := H (code.symm i).2.2
  let mult (i : ℕ) := signValue (code.symm i).2.1
  obtain ⟨P,g,henc⟩ := exists_price_window_encoder W (fun _ => isOpen_Ioo)
    (fun i => nonempty_Ioo.mpr ((edge_strict (hm _)) (Nat.lt_succ_self _))) H'
    (fun _ => hH _) (fun _ => hne _) price hcprice mult
  let Z (s : Bool) (t : ℝ) (ω : Ω) := signValue s * price (path ω) t
  have hZ (s : Bool) : Adapted ℱ (Z s) := fun t => (hadapt t).const_mul _
  have hcZ (s : Bool) (ω : Ω) : Continuous (fun t => Z s t ω) :=
    continuous_const.mul (hcprice.comp (continuous_const.prodMk continuous_id))
  let piece (j : ℕ) (s : Bool) (k : ℕ) := P (code (j,s,k))
  have hin (j : ℕ) (s : Bool) (k : ℕ) : (piece j s k).carrier ⊆
      Ioo (edge (lo j) (hi j) k) (edge (lo j) (hi j) (k+1)) := by
    simpa [piece,W] using henc.inside (code (j,s,k))
  choose T hT hTbounds hTagree using fun j s => oneBranch (hZ s) (hcZ s) (piece j s) g
    (fun k => henc.continuousOn (code (j,s,k))) (hm j) (hin j s)
  let τ (j : ℕ) := (S j).piecewise (T j true) (T j false)
  refine ⟨g, τ, henc.measurable, ?_, ?_, ?_, ?_⟩
  · apply henc.abs_le hB
    intro i x hx t _
    have hx' := hbound (code.symm i).2.2 x hx t
    cases hs : (code.symm i).2.1 <;> simpa [mult, hs, signValue] using hx'
  · intro j
    have hb (s : Bool) (ω : Ω) : (↑(a j) : WithTop ℝ) ≤ ↑(T j s ω) :=
      WithTop.coe_le_coe.mpr ((hlo j).le.trans (hTbounds j s ω).1)
    have hstop := earlier_sign_selects_stopping_time ℱ (a j) (S j) (hS j)
      (fun ω => ↑(T j true ω)) (fun ω => ↑(T j false ω))
      (hT j true) (hT j false) (hb true) (hb false)
    convert hstop using 1
    funext ω
    by_cases hs : ω ∈ S j <;> simp [τ, Set.piecewise, hs]
  · intro j ω
    have hb (s : Bool) : T j s ω ∈ Ioo (a j) (b j) :=
      ⟨(hlo j).trans_le (hTbounds j s ω).1, (hTbounds j s ω).2.trans_lt (hhi j)⟩
    by_cases hs : ω ∈ S j <;> simp [τ, hs, hb]
  · filter_upwards [hclasses] with ω hclass
    obtain ⟨k, hk⟩ := hclass
    intro j
    have he (s : Bool) : g (T j s ω) = signValue s * price (path ω) (T j s ω) := by
      apply hTagree j s ω
      have hx : path ω ∈ H' (code (j,s,k)) := by simpa [H'] using hk
      obtain ⟨t, ht, het⟩ := henc.hit (code (j,s,k)) (path ω) hx
      exact ⟨k,t,ht,by simpa [Z,mult] using het⟩
    by_cases hs : ω ∈ S j
    · simpa [τ, Set.piecewise, hs, knownSign, signValue] using he true
    · have hneg := congrArg Neg.neg (he false)
      simpa [τ, Set.piecewise, hs, knownSign, signValue] using hneg

end
end PoetFormal.EndogenousSpotSampling
