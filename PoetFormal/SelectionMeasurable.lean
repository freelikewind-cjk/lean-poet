import PoetFormal.SelectedRecovery
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Measurability of the actual factor-count selector

Sorted eigenvalues are continuous by Weyl's inequality. Hence the residual
loss and finite scores are measurable, independently of eigenvector choice.
The smallest-minimizer rule includes ties. This does not claim that the
classically chosen eigenvectors themselves are measurable.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix BigOperators Topology Matrix.Norms.Elementwise
namespace PoetFormal
noncomputable section

local instance {p T : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin T) ℝ) := MeasurableSpace.pi
local instance {p T : ℕ} : BorelSpace (Matrix (Fin p) (Fin T) ℝ) :=
  inferInstanceAs (BorelSpace (Fin p → Fin T → ℝ))

theorem timeEigenvalues_dist_le {p T : ℕ} (X Y : Matrix (Fin p) (Fin T) ℝ) (i : Fin T) :
    dist (timeEigenvalues X i) (timeEigenvalues Y i) ≤
      dist (Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram X))
        (Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram Y)) := by
  have h := (timeGramSymmetric X).abs_eigenvalues_sub_le_opNorm (timeGramSymmetric Y) (by simp) i
  have he : (Matrix.toEuclideanLin (timeGram X) - Matrix.toEuclideanLin (timeGram Y)).toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram X - timeGram Y) := by
    rw [← map_sub]
    rfl
  rw [he] at h
  simpa only [dist_eq_norm,Real.norm_eq_abs,map_sub,timeEigenvalues] using h

theorem timeGram_continuous {p T : ℕ} :
    Continuous (timeGram : Matrix (Fin p) (Fin T) ℝ → Matrix (Fin T) (Fin T) ℝ) := by
  unfold timeGram
  have hi : Continuous (fun Y : Matrix (Fin p) (Fin T) ℝ => Y) := continuous_id
  exact (hi.matrix_transpose.matrix_mul hi).const_smul (T : ℝ)⁻¹

theorem timeEigenvalues_continuous {p T : ℕ} (i : Fin T) :
    Continuous (fun Y : Matrix (Fin p) (Fin T) ℝ => timeEigenvalues Y i) := by
  have hc : Continuous (fun Y : Matrix (Fin p) (Fin T) ℝ =>
      Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (timeGram Y)) :=
    (Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp
      timeGram_continuous
  apply continuous_iff_continuousAt.mpr
  intro Y
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := Y)) ε hε
  exact ⟨δ,hδ,fun X hX => (timeEigenvalues_dist_le X Y i).trans_lt (hclose hX)⟩

theorem pcaResidualLoss_continuous {p T K : ℕ} (hK : K ≤ T) (hT : 0 < T) :
    Continuous (fun Y : Matrix (Fin p) (Fin T) ℝ => pcaResidualLoss Y hK) := by
  simp_rw [pcaResidualLoss_eq_energy_sub _ hK hT,matrixFrobenius_sq]
  have he : Continuous (fun Y : Matrix (Fin p) (Fin T) ℝ => matrixEntrySquareSum Y) := by
    unfold matrixEntrySquareSum
    fun_prop
  exact ((he.div_const T).sub (continuous_finsetSum _ fun k _ =>
    timeEigenvalues_continuous (Fin.castLE hK k))).div_const p

theorem leastScoreMin_eq_iff {m : ℕ} (score : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    leastScoreMin score = k ↔
      (∀ j, score k ≤ score j) ∧ (∀ j, j < k → score k < score j) := by
  constructor
  · intro he
    constructor
    · simpa only [he] using leastScoreMin_le score
    · intro j hj
      by_contra h
      have hjmin : ∀ i, score j ≤ score i := fun i =>
        (le_of_not_gt h).trans (by simpa only [he] using leastScoreMin_le score i)
      have hle := leastScoreMin_le_of_min score j hjmin
      rw [he] at hle
      exact (not_lt_of_ge hle) hj
  · rintro ⟨hmin,hstrict⟩
    have hle := leastScoreMin_le_of_min score k hmin
    apply le_antisymm hle
    by_contra h
    exact (not_lt_of_ge (leastScoreMin_le score k)) (hstrict _ (lt_of_not_ge h))

theorem leastScoreMin_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (score : Ω → Fin (m + 1) → ℝ) (hscore : ∀ k, Measurable (fun ω => score ω k)) :
    Measurable (fun ω => leastScoreMin (score ω)) := by
  apply measurable_to_countable'
  intro k
  have he : (fun ω => leastScoreMin (score ω)) ⁻¹' {k} =
      {ω | ∀ j, score ω k ≤ score ω j} ∩ {ω | ∀ j, j < k → score ω k < score ω j} := by
    ext ω
    exact leastScoreMin_eq_iff (score ω) k
  rw [he]
  simpa only [Set.ofPred_forall] using (MeasurableSet.iInter fun j => measurableSet_le (hscore k) (hscore j)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun (_ : j < k) =>
      measurableSet_lt (hscore k) (hscore j))

theorem pcaSelectedCount_measurable {p T M : ℕ} (hM : M ≤ T) (hT : 0 < T) (g : ℝ) :
    Measurable (fun Y : Matrix (Fin p) (Fin T) ℝ => pcaSelectedCount Y hM g) := by
  apply leastScoreMin_measurable
  intro k
  exact ((pcaResidualLoss_continuous ((Nat.le_of_lt_succ k.isLt).trans hM) hT).mul
    continuous_const).measurable

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K M : ℕ} {S : FactorSourceParameters}

theorem observed_measurable (G : FixedFactorSource Ω E μ p T K S) : Measurable G.observed := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro t
  change Measurable (fun ω => (∑ k, G.B i k * G.f k (G.Z (t : ℤ) ω)) + G.u i (G.Z (t : ℤ) ω))
  exact (Finset.measurable_sum _ fun k _ =>
    ((G.measurable_f k).comp (G.measurable_Z _)).const_mul _).add
      ((G.measurable_u i).comp (G.measurable_Z _))

theorem selectedCount_measurable (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g : ℝ) :
    Measurable (G.selectedCount hM g) :=
  (measurable_of_countable (fun j : Fin (M + 1) => j.val)).comp
    ((pcaSelectedCount_measurable hM G.hT g).comp G.observed_measurable)

theorem selection_error_measurableSet (G : FixedFactorSource Ω E μ p T K S) (hM : M ≤ T) (g : ℝ) :
    MeasurableSet {ω | G.selectedCount hM g ω ≠ K} :=
  (measurableSet_eq_fun (G.selectedCount_measurable hM g) measurable_const).compl

theorem selected_count_correct_probability_tendsto_one
    {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n)) :
    Tendsto (fun n => (μ n).real {ω | (G n).selectedCount (hM n) (g n) ω = K}) atTop (𝓝 1) := by
  have h := selection_original_IC_consistency μ G hM hKM hp hT hgrowth hTp hc hpop g hg
  have he n : (μ n).real {ω | (G n).selectedCount (hM n) (g n) ω = K} =
      1 - (μ n).real {ω | (G n).selectedCount (hM n) (g n) ω ≠ K} := by
    rw [show {ω | (G n).selectedCount (hM n) (g n) ω = K} =
      {ω | (G n).selectedCount (hM n) (g n) ω ≠ K}ᶜ by ext ω; simp]
    rw [measureReal_compl ((G n).selection_error_measurableSet (hM n) (g n))]
    simp
  simp_rw [he]
  simpa only [sub_zero,selectedCount,observed] using tendsto_const_nhds.sub h

end FixedFactorSource
end
end PoetFormal
