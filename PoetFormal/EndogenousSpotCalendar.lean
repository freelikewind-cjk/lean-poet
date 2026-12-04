import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Local calendar concentration for the original duration-weighted filter.
Only the innovations, indexed in transaction order, are independent in the
finite-sample sub-Gaussian theorem. The actual calendar selector can use all
innovations and all other market information. -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ENNReal NNReal

namespace PoetFormal.EndogenousSpotCalendar

noncomputable section

/-- Coefficient of the standardized mark in one quote of LLZ (2.7).
`level` is the common per-asset noise multiplier, e.g. n^(-β). -/
def durationWeight (L χ : ℝ → ℝ) (b u level left right : ℝ) : ℝ :=
  level * (right - left) * (L ((right-u)/b) / b) * χ right

def noiseSum {Ω J : Type*} (s : Finset J) (weight : J → ℝ) (e : J → Ω → ℝ)
    (ω : Ω) : ℝ := ∑ j ∈ s, weight j * e j ω

def weightSquare (x : ℝ) : ℝ≥0 := ⟨x^2, sq_nonneg x⟩

def proxy {J : Type*} (s : Finset J) (weight : J → ℝ) (c : J → ℝ≥0) : ℝ≥0 :=
  ∑ j ∈ s, weightSquare (weight j) * c j

theorem fixed_calendar_subgaussian {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset J) (weight : J → ℝ) (e : J → Ω → ℝ) (c : J → ℝ≥0)
    (hi : iIndepFun e μ) (hg : ∀ j ∈ s, HasSubgaussianMGF (e j) (c j) μ) :
    HasSubgaussianMGF (noiseSum s weight e) (proxy s weight c) μ := by
  have hscaled : iIndepFun (fun j ω => weight j * e j ω) μ :=
    hi.comp (fun j x => weight j * x) (fun _ => measurable_const.mul measurable_id)
  exact HasSubgaussianMGF.sum_of_iIndepFun hscaled (fun j hj => (hg j hj).const_mul _)

theorem abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (hg : HasSubgaussianMGF X c μ) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-x^2/(2*c)) := by
  have sub : {ω | x ≤ |X ω|} ⊆ {ω | x ≤ X ω} ∪ {ω | x ≤ (-X) ω} := by
    intro ω h
    change x ≤ |X ω| at h
    by_cases hpos : 0 ≤ X ω
    · exact Or.inl (by simpa [abs_of_nonneg hpos] using h)
    · exact Or.inr (by simpa [abs_of_neg (lt_of_not_ge hpos)] using h)
  calc
    _ ≤ μ.real ({ω | x ≤ X ω} ∪ {ω | x ≤ (-X) ω}) := measureReal_mono sub
    _ ≤ _ := (measureReal_union_le _ _).trans
      ((add_le_add (hg.measure_ge_le hx) (hg.neg.measure_ge_le hx)).trans_eq (two_mul _).symm)

/-- Finite-sample two-sided tail at a data-selected local calendar. No
measurability or independence of the selector is needed for this upper bound. -/
theorem selected_calendar_noise_tail {Ω J K : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset J) (menu : Finset K)
    (w : K → J → ℝ) (e : J → Ω → ℝ) (c : J → ℝ≥0)
    (choose : Ω → K) (hm : ∀ ω, choose ω ∈ menu)
    (hi : iIndepFun e μ) (hg : ∀ j ∈ s, HasSubgaussianMGF (e j) (c j) μ)
    {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | x ≤ |noiseSum s (w (choose ω)) e ω|} ≤
      ∑ k ∈ menu, 2 * Real.exp (-x^2/(2 * (proxy s (w k) c : ℝ))) := by
  classical
  let A (k : K) := {ω | x ≤ |noiseSum s (w k) e ω|}
  have sub : {ω | x ≤ |noiseSum s (w (choose ω)) e ω|} ⊆ ⋃ k ∈ menu, A k := by
    intro ω h
    exact mem_iUnion₂.mpr ⟨choose ω, hm ω, h⟩
  exact (measureReal_mono (μ := μ) sub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le menu A).trans
    (Finset.sum_le_sum (fun k _ =>
      abs_tail (fixed_calendar_subgaussian μ s (w k) e c hi hg) hx)))

/-- Simultaneous probability for assets and windows with arbitrary dependence
between assets and between all calendar choices. Only the local menu size is
paid for each asset/window. The weights are precisely those of (2.7). -/
theorem simultaneous_llz_noise_tail {Ω I J K : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (views : Finset I) (s : Finset J)
    (menu : I → Finset K) (L : ℝ → ℝ) (χ : I → ℝ → ℝ) (b : ℝ)
    (center level : I → ℝ) (left right : I → K → J → ℝ)
    (e : I → J → Ω → ℝ) (c : I → J → ℝ≥0) (choose : I → Ω → K)
    (hm : ∀ i ∈ views, ∀ ω, choose i ω ∈ menu i)
    (hi : ∀ i ∈ views, iIndepFun (e i) μ)
    (hg : ∀ i ∈ views, ∀ j ∈ s, HasSubgaussianMGF (e i j) (c i j) μ)
    (x : I → ℝ) (hx : ∀ i ∈ views, 0 ≤ x i) :
    let w i k j := durationWeight L (χ i) b (center i) (level i) (left i k j) (right i k j)
    μ.real {ω | ∃ i ∈ views, x i ≤ |noiseSum s (w i (choose i ω)) (e i) ω|} ≤
      ∑ i ∈ views, ∑ k ∈ menu i, 2 * Real.exp (-(x i)^2/(2*(proxy s (w i k) (c i) : ℝ))) := by
  classical
  intro w
  let A (i : I) := {ω | x i ≤ |noiseSum s (w i (choose i ω)) (e i) ω|}
  have sub : {ω | ∃ i ∈ views, x i ≤ |noiseSum s (w i (choose i ω)) (e i) ω|} ⊆
      ⋃ i ∈ views, A i := by
    intro ω h
    obtain ⟨i, hi', hv⟩ := h
    exact mem_iUnion₂.mpr ⟨i, hi', hv⟩
  exact (measureReal_mono (μ := μ) sub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le views A).trans
    (Finset.sum_le_sum (fun i hv =>
      selected_calendar_noise_tail μ s (menu i) (w i) (e i) (c i) (choose i) (hm i hv)
        (hi i hv) (hg i hv) (hx i hv))))

/-- Under a reference distribution independent of the marks, a bound for each
fixed local record integrates to the same bound, including on continuous
spaces of possible calendars. -/
theorem reference_calendar_tail {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (R : Measure C) (μ : Measure E) [IsProbabilityMeasure R] [SFinite μ]
    {A : Set (C × E)} (ha : MeasurableSet A) (q : ℝ≥0∞)
    (hsec : ∀ c, μ (Prod.mk c ⁻¹' A) ≤ q) : R.prod μ A ≤ q := by
  rw [Measure.prod_apply ha]
  calc
    _ ≤ ∫⁻ _ : C, q ∂R := lintegral_mono hsec
    _ = q := by simp

/-- The local dominance assumption is imposed on all events of the timing
channel. Here it transmits a fixed-calendar tail bound to that channel. -/
theorem dependent_calendar_tail {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (P : Measure (C × E)) (R : Measure C) (μ : Measure E)
    [IsProbabilityMeasure R] [SFinite μ] (D δ q : ℝ≥0∞) (γ : ℝ) (hγ : 0 ≤ γ)
    (hdom : ∀ A : Set (C × E), MeasurableSet A → P A ≤ D * (R.prod μ A)^γ + δ)
    {A : Set (C × E)} (ha : MeasurableSet A) (hsec : ∀ c, μ (Prod.mk c ⁻¹' A) ≤ q) :
    P A ≤ D * q^γ + δ := by
  apply (hdom A ha).trans
  exact add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow (reference_calendar_tail R μ ha q hsec) hγ) D) le_rfl

end
end PoetFormal.EndogenousSpotCalendar
