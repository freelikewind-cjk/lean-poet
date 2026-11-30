import PoetFormal.DCCRankOneSOFAR
import PoetFormal.DCCBiasSampleGarch
import PoetFormal.DCCAuxQmlBounds
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Measurable exact fitting rules determined by the finite data, including
the empty sample. -/

open MeasureTheory
open scoped Matrix BigOperators

namespace PoetFormal.DCC

noncomputable section

/-- The same measurable marginal QML fitting rule can be used for any
number of columns in every sample, including samples of size zero. -/
theorem exists_panel_marginalQmlFit (p : ℕ → ℕ) :
    ∃ fit : ∀ n, Fin (p n) → (Fin n → ℝ) → MarginalQmlParam,
      (∀ n i, Measurable (fit n i)) ∧ ∀ n i (x : ℕ → ℝ) θ,
        marginalQmlLoss (fit n i (fun j => x j.val)) x n ≤ marginalQmlLoss θ x n := by
  choose g hg hm using exists_marginalQmlEstimator
  exact ⟨fun n _ => g n,fun n _ => hg n,fun n _ => hm n⟩

/-- This compact sub-box satisfies the strict positive-persistence
constraint of the marginal GARCH fit. It contains both witness truths. -/
def legalMarginalFitSet : Set MarginalQmlParam := {θ | (1/8 : ℝ) ≤ θ.val.2.2}

theorem trueMarginalQmlParam_mem_legal : trueMarginalQmlParam ∈ legalMarginalFitSet := by
  norm_num [legalMarginalFitSet,trueMarginalQmlParam]

theorem auxUnitQmlParam_mem_legal : auxUnitQmlParam ∈ legalMarginalFitSet := by
  norm_num [legalMarginalFitSet,auxUnitQmlParam]

theorem legalMarginalFitSet_persistence {θ : MarginalQmlParam} (hθ : θ ∈ legalMarginalFitSet) :
    0 < θ.val.2.1+θ.val.2.2 ∧ θ.val.2.1+θ.val.2.2 < 1 := by
  change (1/8 : ℝ) ≤ θ.val.2.2 at hθ
  constructor <;> linarith only [hθ,θ.property.1.2.1,θ.property.2.2.1,θ.property.2.2.2]

/-- For each panel row and sample size, select a measurable exact minimum
on the legal compact sub-box. The last conclusion gives both comparisons
used by the variance-consistency proofs. -/
theorem exists_legal_panel_marginalQmlFit (p : ℕ → ℕ) :
    ∃ fit : ∀ n, Fin (p n) → (Fin n → ℝ) → MarginalQmlParam,
      (∀ n i, Measurable (fit n i)) ∧ (∀ n i y, fit n i y ∈ legalMarginalFitSet) ∧
      (∀ n i (x : ℕ → ℝ) θ, θ ∈ legalMarginalFitSet →
        marginalQmlLoss (fit n i (fun j => x j.val)) x n ≤ marginalQmlLoss θ x n) ∧
      ∀ n i (x : ℕ → ℝ),
        marginalQmlLoss (fit n i (fun j => x j.val)) x n ≤ marginalQmlLoss trueMarginalQmlParam x n ∧
        marginalQmlLoss (fit n i (fun j => x j.val)) x n ≤ marginalQmlLoss auxUnitQmlParam x n := by
  have hv : Continuous (fun θ : MarginalQmlParam => θ.val.2.2) :=
    (continuous_subtype_val : Continuous (Subtype.val : MarginalQmlParam → ℝ × ℝ × ℝ)).snd.snd
  have hc : IsClosed legalMarginalFitSet := isClosed_le continuous_const hv
  let : CompactSpace legalMarginalFitSet := isCompact_iff_compactSpace.mp
    (isCompact_univ.of_isClosed_subset hc (Set.subset_univ _))
  let : Nonempty legalMarginalFitSet := ⟨⟨trueMarginalQmlParam,trueMarginalQmlParam_mem_legal⟩⟩
  let path (n : ℕ) (y : Fin n → ℝ) (k : ℕ) := if h : k < n then y ⟨k,h⟩ else 0
  have h (n : ℕ) := exists_measurable_compactMinimizer
    (fun (y : Fin n → ℝ) (θ : legalMarginalFitSet) => marginalQmlLoss θ.val (path n y) n)
    (fun y => (marginalQmlLoss_continuous (path n y) n).comp continuous_subtype_val)
    (fun θ => marginalQmlLoss_measurable θ.val n)
  choose g hg hm using h
  let fit (n : ℕ) (_ : Fin (p n)) (y : Fin n → ℝ) := (g n y).val
  have hFit n (i : Fin (p n)) (x : ℕ → ℝ) (θ : MarginalQmlParam) (hθ : θ ∈ legalMarginalFitSet) :
      marginalQmlLoss (fit n i (fun j => x j.val)) x n ≤ marginalQmlLoss θ x n := by
    let y (j : Fin n) := x j.val
    have hp : ∀ k < n, path n y k = x k := fun k hk => dite_eq_left hk
    have hh := hm n y ⟨θ,hθ⟩
    change marginalQmlLoss (fit n i y) (path n y) n ≤ marginalQmlLoss θ (path n y) n at hh
    rwa [marginalQmlLoss_depends_on_sample _ n hp,marginalQmlLoss_depends_on_sample _ n hp] at hh
  exact ⟨fit,fun n _ => measurable_subtype_coe.comp (hg n),fun n _ y => (g n y).property,hFit,
    fun n i x => ⟨hFit n i x _ trueMarginalQmlParam_mem_legal,hFit n i x _ auxUnitQmlParam_mem_legal⟩⟩

end
end PoetFormal.DCC
