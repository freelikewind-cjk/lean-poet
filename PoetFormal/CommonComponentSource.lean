import PoetFormal.CommonComponentBounds

/-! # Actual common-component error and its four exceptional events -/
open MeasureTheory
open scoped Matrix
namespace PoetFormal.FixedFactorSource
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K : ℕ} {S : FactorSourceParameters}

def commonError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : Matrix (Fin p) (Fin T) ℝ :=
  G.residuals ω - pcaResidual (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT

theorem commonError_eq_reconstruction (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) :
    G.commonError ω =
      pcaLoadings (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT *
      (pcaFactors (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT)ᵀ - G.B * (G.factors ω)ᵀ := by
  unfold commonError pcaResidual
  abel

theorem factor_error_entry_le_max (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    (t : Fin T) (k : Fin K) :
    |(pcaFactors (G.B * (G.factors ω)ᵀ + G.residuals ω) G.hKT -
      G.factors ω * pcaAlignmentTranspose G.B (G.factors ω) (G.residuals ω) G.hKT) t k| ≤
      G.maxError ω := by
  have h := PiLp.norm_apply_le (pcaFactorErrorRow G.B (G.factors ω) (G.residuals ω) G.hKT t) k
  apply (show _ ≤ ‖pcaFactorErrorRow G.B (G.factors ω) (G.residuals ω) G.hKT t‖ from h).trans
  exact Finset.le_sup' (fun t => ‖pcaFactorErrorRow G.B (G.factors ω) (G.residuals ω) G.hKT t‖)
    (Finset.mem_univ t)

theorem common_entry_error_of_source (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {l e a f : ℝ} (hl : 0 ≤ l) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hl1 : l ≤ 1) (ha1 : a ≤ 1)
    (hL : ∀ i j, |G.loadingError ω i j| ≤ l) (hE : G.maxError ω ≤ e)
    (hA : G.alignmentError ω ≤ a) (hF : ∀ t j, |G.factors ω t j| ≤ f)
    (i : Fin p) (t : Fin T) :
    |G.commonError ω i t| ≤ commonComponentRadius K S.C l e a f :=
  pca_common_entry_error_bound G.B (G.factors ω) (G.residuals ω) G.hKT
    S.hC hl he ha hl1 ha1 G.loading_bound hF hL
    (fun t k => (G.factor_error_entry_le_max ω t k).trans hE) hA i t

theorem common_entry_error_tail [IsProbabilityMeasure μ]
    (G : FixedFactorSource Ω E μ p T K S)
    {l e a f : ℝ} (hl : 0 ≤ l) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hl1 : l ≤ 1) (ha1 : a ≤ 1) :
    μ.real {ω | ∃ i t, commonComponentRadius K S.C l e a f < |G.commonError ω i t|} ≤
      (μ.real {ω | ∃ i j, l < |G.loadingError ω i j|} + μ.real {ω | e < |G.maxError ω|}) +
      (μ.real {ω | a < |G.alignmentError ω|} + μ.real {ω | ∃ t j, f < |G.factors ω t j|}) := by
  let A := {ω | ∃ i j, l < |G.loadingError ω i j|}
  let B := {ω | e < |G.maxError ω|}
  let C := {ω | a < |G.alignmentError ω|}
  let D := {ω | ∃ t j, f < |G.factors ω t j|}
  apply (measureReal_mono (μ := μ) (s₂ := (A ∪ B) ∪ (C ∪ D)) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  rintro ω ⟨i,t,hit⟩
  by_contra hbad
  simp only [A, B, C, D, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hbad
  exact (not_lt_of_ge (G.common_entry_error_of_source ω hl he ha hl1 ha1 hbad.1.1
    ((le_abs_self _).trans hbad.1.2) ((le_abs_self _).trans hbad.2.1) hbad.2.2 i t)) hit

end
end PoetFormal.FixedFactorSource
