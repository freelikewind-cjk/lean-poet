import PoetFormal.SelectionMeasurable

/-!
# Measurability of the actual PCA estimates

The estimates use the explicit ordered eigenbasis in `FactorPCA`. These
statements cover rank changes, repeated eigenvalues, zero selected rank,
and the residual at the actual data-selected dimension.
-/

open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.Elementwise
namespace PoetFormal
noncomputable section

local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi
local instance {p T : ℕ} : BorelSpace (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (BorelSpace (Fin p → Fin T → ℝ))
local instance {p T : ℕ} : MeasurableAdd₂ (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (MeasurableAdd₂ (Fin p → Fin T → ℝ))
local instance {p T : ℕ} : MeasurableSub₂ (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (MeasurableSub₂ (Fin p → Fin T → ℝ))
local instance {p T : ℕ} : MeasurableSMul₂ ℝ (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (MeasurableSMul₂ ℝ (Fin p → Fin T → ℝ))

variable {Ω : Type*} [MeasurableSpace Ω] {p T K J M : ℕ}

theorem matrix_mul_measurable {a b c : ℕ}
    (A : Ω → Matrix (Fin a) (Fin b) ℝ) (B : Ω → Matrix (Fin b) (Fin c) ℝ)
    (hA : Measurable A) (hB : Measurable B) : Measurable fun ω => A ω * B ω := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable fun ω => ∑ k, A ω i k * B ω k j
  exact Finset.measurable_sum _ fun k _ =>
    ((hA.eval (a := i)).eval (a := k)).mul ((hB.eval (a := k)).eval (a := j))

theorem matrix_transpose_measurable {a b : ℕ}
    (A : Ω → Matrix (Fin a) (Fin b) ℝ) (hA : Measurable A) :
    Measurable fun ω => (A ω)ᵀ :=
  .of_eval fun _ => .of_eval fun _ => hA.eval.eval

theorem timeEigenbasis_measurable (i : Fin T) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ => timeEigenbasis Y i) := by
  have hc : Continuous (fun Y : Matrix (Fin p) (Fin T) ℝ =>
      Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram Y)) :=
    (Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp
      timeGram_continuous
  exact canonicalEigenbasis_measurable _ timeGramSymmetric (by simp) hc.measurable
    (fun j => (timeEigenvalues_continuous j).measurable) _ i

theorem pcaFactors_measurable (hK : K ≤ T) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ => pcaFactors Y hK) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro k
  exact (((WithLp.measurable_ofLp 2 (Fin T → ℝ)).comp
    (timeEigenbasis_measurable (Fin.castLE hK k))).eval (a := t)).const_mul _

theorem pcaLoadings_measurable (hK : K ≤ T) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ => pcaLoadings Y hK) :=
  (matrix_mul_measurable _ _ measurable_id (pcaFactors_measurable hK)).const_smul (T : ℝ)⁻¹

theorem pcaResidual_measurable (hK : K ≤ T) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ => pcaResidual Y hK) :=
  measurable_id.sub (matrix_mul_measurable _ _ (pcaLoadings_measurable hK)
    (matrix_transpose_measurable _ (pcaFactors_measurable hK)))

theorem selectedPcaResidual_measurable (hM : M ≤ T) (hT : 0 < T) (g : ℝ) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ => selectedPcaResidual Y hM g) := by
  have hp : Measurable (fun z : Matrix (Fin p) (Fin T) ℝ × Fin (M + 1) =>
      pcaResidual z.1 ((Nat.le_of_lt_succ z.2.isLt).trans hM)) :=
    measurable_from_prod_countable_left fun j =>
      pcaResidual_measurable (p := p) ((Nat.le_of_lt_succ j.isLt).trans hM)
  exact hp.comp (measurable_id.prodMk (pcaSelectedCount_measurable hM hT g))

theorem measurable_sigma_constructor {ι : Type*} {V : ι → Type*}
    [∀ j, MeasurableSpace (V j)] (i : ι) : Measurable (Sigma.mk i : V i → Sigma V) :=
  Measurable.of_le_map (iInf_le _ i)

/-- A disjoint-union codomain records the actual selected dimension together
with its factor matrix; no padding or replacement on selection errors. -/
theorem selectedPcaFactors_sigma_measurable (hM : M ≤ T) (hT : 0 < T) (g : ℝ) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ =>
      (⟨pcaSelectedCount Y hM g, selectedPcaFactors Y hM g⟩ :
        (j : Fin (M + 1)) × Matrix (Fin T) (Fin j.val) ℝ)) := by
  have hp : Measurable (fun z : Matrix (Fin p) (Fin T) ℝ × Fin (M + 1) =>
      (⟨z.2, pcaFactors z.1 ((Nat.le_of_lt_succ z.2.isLt).trans hM)⟩ :
        (j : Fin (M + 1)) × Matrix (Fin T) (Fin j.val) ℝ)) := by
    apply measurable_from_prod_countable_left
    intro j
    exact (measurable_sigma_constructor j).comp
      (pcaFactors_measurable (p := p) ((Nat.le_of_lt_succ j.isLt).trans hM))
  exact hp.comp (measurable_id.prodMk (pcaSelectedCount_measurable hM hT g))

theorem selectedPcaLoadings_sigma_measurable (hM : M ≤ T) (hT : 0 < T) (g : ℝ) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ =>
      (⟨pcaSelectedCount Y hM g, selectedPcaLoadings Y hM g⟩ :
        (j : Fin (M + 1)) × Matrix (Fin p) (Fin j.val) ℝ)) := by
  have hp : Measurable (fun z : Matrix (Fin p) (Fin T) ℝ × Fin (M + 1) =>
      (⟨z.2, pcaLoadings z.1 ((Nat.le_of_lt_succ z.2.isLt).trans hM)⟩ :
        (j : Fin (M + 1)) × Matrix (Fin p) (Fin j.val) ℝ)) := by
    apply measurable_from_prod_countable_left
    intro j
    exact (measurable_sigma_constructor j).comp
      (pcaLoadings_measurable (p := p) ((Nat.le_of_lt_succ j.isLt).trans hM))
  exact hp.comp (measurable_id.prodMk (pcaSelectedCount_measurable hM hT g))

theorem pcaRectangularAlignment_measurable (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hF : Measurable F) (hU : Measurable U) (hJ : J ≤ T) :
    Measurable fun ω => pcaRectangularAlignment B (F ω) (U ω) hJ := by
  have hY : Measurable fun ω => B * (F ω)ᵀ + U ω :=
    (matrix_mul_measurable _ _ measurable_const (matrix_transpose_measurable F hF)).add hU
  have hd : Measurable fun ω => Matrix.diagonal
      (fun j => (pcaEigenvalues (B * (F ω)ᵀ + U ω) hJ j)⁻¹) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact ((timeEigenvalues_continuous _).measurable.comp hY).inv
    · exact measurable_const
  exact (matrix_mul_measurable _ _
    (matrix_mul_measurable _ _
      (matrix_mul_measurable (fun _ => Bᵀ * B) _ measurable_const (matrix_transpose_measurable F hF))
      ((pcaFactors_measurable hJ).comp hY)) hd).const_smul (T : ℝ)⁻¹

theorem pcaFactorMaxErrorAt_measurable (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hF : Measurable F) (hU : Measurable U) (hJ : J ≤ T) (hT : 0 < T) :
    Measurable fun ω => pcaFactorMaxErrorAt B (F ω) (U ω) hJ hT := by
  have hY : Measurable fun ω => B * (F ω)ᵀ + U ω :=
    (matrix_mul_measurable _ _ measurable_const (matrix_transpose_measurable F hF)).add hU
  have he := ((pcaFactors_measurable hJ).comp hY).sub
    (matrix_mul_measurable _ _ hF (pcaRectangularAlignment_measurable B F U hF hU hJ))
  have hm := Finset.measurable_sup' (observation_times_nonempty hT)
    (fun t _ => ((WithLp.measurable_toLp 2 (Fin J → ℝ)).comp (he.eval (a := t))).norm)
  convert hm using 1
  ext ω
  rw [Finset.sup'_apply]
  rfl

theorem pcaLoadingMaxErrorAt_measurable (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hF : Measurable F) (hU : Measurable U) (hJ : J ≤ T) (hp : 0 < p) :
    Measurable fun ω => pcaLoadingMaxErrorAt B (F ω) (U ω) hJ hp := by
  have hY : Measurable fun ω => B * (F ω)ᵀ + U ω :=
    (matrix_mul_measurable _ _ measurable_const (matrix_transpose_measurable F hF)).add hU
  have he := ((pcaLoadings_measurable hJ).comp hY).sub
    (matrix_mul_measurable (fun _ => B) _ measurable_const
      (pcaRectangularAlignment_measurable B F U hF hU hJ))
  have hm := Finset.measurable_sup' (observation_times_nonempty hp)
    (fun i _ => ((WithLp.measurable_toLp 2 (Fin J → ℝ)).comp (he.eval (a := i))).norm)
  convert hm using 1
  ext ω
  rw [Finset.sup'_apply]
  rfl

theorem measurable_selected_dimension {V : Type*} [MeasurableSpace V]
    (Y : Ω → Matrix (Fin p) (Fin T) ℝ) (hY : Measurable Y)
    (hM : M ≤ T) (hT : 0 < T) (g : ℝ) (v : Fin (M + 1) → Ω → V)
    (hv : ∀ j, Measurable (v j)) :
    Measurable fun ω => v (pcaSelectedCount (Y ω) hM g) ω := by
  have hm : Measurable (fun z : Ω × Fin (M + 1) => v z.2 z.1) :=
    measurable_from_prod_countable_left hv
  exact hm.comp (measurable_id.prodMk ((pcaSelectedCount_measurable hM hT g).comp hY))

theorem selectedFactorMaxError_measurable (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hF : Measurable F) (hU : Measurable U) (hM : M ≤ T) (hT : 0 < T) (g : ℝ) :
    Measurable fun ω => selectedFactorMaxError B (F ω) (U ω) hM g hT := by
  have hY : Measurable fun ω => B * (F ω)ᵀ + U ω :=
    (matrix_mul_measurable _ _ measurable_const (matrix_transpose_measurable F hF)).add hU
  exact measurable_selected_dimension _ hY hM hT g
    (fun j ω => pcaFactorMaxErrorAt B (F ω) (U ω) ((Nat.le_of_lt_succ j.isLt).trans hM) hT)
    (fun _ => pcaFactorMaxErrorAt_measurable B F U hF hU _ hT)

theorem selectedLoadingMaxError_measurable (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Ω → Matrix (Fin T) (Fin K) ℝ) (U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (hF : Measurable F) (hU : Measurable U) (hM : M ≤ T)
    (hT : 0 < T) (hp : 0 < p) (g : ℝ) :
    Measurable fun ω => selectedLoadingMaxError B (F ω) (U ω) hM g hp := by
  have hY : Measurable fun ω => B * (F ω)ᵀ + U ω :=
    (matrix_mul_measurable _ _ measurable_const (matrix_transpose_measurable F hF)).add hU
  exact measurable_selected_dimension _ hY hM hT g
    (fun j ω => pcaLoadingMaxErrorAt B (F ω) (U ω) ((Nat.le_of_lt_succ j.isLt).trans hM) hp)
    (fun _ => pcaLoadingMaxErrorAt_measurable B F U hF hU _ hp)

namespace FixedFactorSource
variable {E : Type*} [MeasurableSpace E] {μ : Measure Ω} {S : FactorSourceParameters}

theorem factors_measurable (G : FixedFactorSource Ω E μ p T K S) : Measurable G.factors :=
  .of_eval fun t => .of_eval fun k => (G.measurable_f k).comp (G.measurable_Z (t : ℤ))

theorem residuals_measurable (G : FixedFactorSource Ω E μ p T K S) : Measurable G.residuals :=
  .of_eval fun i => .of_eval fun t => (G.measurable_u i).comp (G.measurable_Z (t : ℤ))

theorem selectedFactorError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) : Measurable (G.selectedFactorError hM g) :=
  selectedFactorMaxError_measurable G.B G.factors G.residuals
    G.factors_measurable G.residuals_measurable hM G.hT g

theorem selectedLoadingError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) : Measurable (G.selectedLoadingError hM g) :=
  selectedLoadingMaxError_measurable G.B G.factors G.residuals
    G.factors_measurable G.residuals_measurable hM G.hT G.hp g

theorem selectedResidualRowError_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g : ℝ) (i : Fin p) :
    Measurable fun ω => G.selectedResidualRowError hM g ω i := by
  have he := G.residuals_measurable.sub
    ((selectedPcaResidual_measurable hM G.hT g).comp G.observed_measurable)
  exact (Finset.measurable_sum _ fun t _ =>
    ((he.eval (a := i)).eval (a := t)).pow_const 2).div_const _

theorem selected_recovery_events_measurable (G : FixedFactorSource Ω E μ p T K S)
    (hM : M ≤ T) (g a b c : ℝ) :
    MeasurableSet {ω | a < G.selectedFactorError hM g ω} ∧
    MeasurableSet {ω | b < G.selectedLoadingError hM g ω} ∧
    MeasurableSet {ω | ∃ i, c < G.selectedResidualRowError hM g ω i} := by
  refine ⟨measurableSet_lt measurable_const (G.selectedFactorError_measurable hM g),
    measurableSet_lt measurable_const (G.selectedLoadingError_measurable hM g), ?_⟩
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion
    (fun i => measurableSet_lt measurable_const (G.selectedResidualRowError_measurable hM g i))

end FixedFactorSource

end
end PoetFormal
