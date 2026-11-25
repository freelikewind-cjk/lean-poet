import PoetFormal.Concentration
import PoetFormal.SampleCovarianceBasic

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

noncomputable section
namespace PoetFormal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def populationSecondMoment {ι : Type*} (μ : Measure Ω) (Y : Ω → ι → ℝ) :
    Matrix ι ι ℝ := fun i j => ∫ ω, Y ω i * Y ω j ∂μ

omit [IsProbabilityMeasure μ] in
theorem populationSecondMoment_symmetric {ι : Type*} (Y : Ω → ι → ℝ) (i j : ι) :
    populationSecondMoment μ Y i j = populationSecondMoment μ Y j i := by
  simp only [populationSecondMoment, mul_comm]

omit [IsProbabilityMeasure μ] in
/-- A finite union bound with a common real probability bound. -/
theorem measureReal_exists_le {ι : Type*} [Fintype ι] (E : ι → Set Ω) {a : ℝ}
    (h : ∀ i, μ.real (E i) ≤ a) :
    μ.real {ω | ∃ i, ω ∈ E i} ≤ (Fintype.card ι : ℝ) * a := by
  have he : {ω | ∃ i, ω ∈ E i} = ⋃ i, E i := by ext ω; simp
  rw [he]
  calc
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Entrywise concentration of the uncentered empirical second moment.
Only independence across whole observation vectors is required. -/
theorem sampleSecondMoment_entry_tail {n p : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K r : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hr : 0 ≤ r) (i j : Fin p) :
    μ.real {ω | r < |sampleSecondMoment X ω i j - Sigma i j|} ≤
      bernsteinTail n (centeredPsi1Scale (K ^ 2)) r := by
  let Z : Fin n → Ω → ℝ := fun k ω => X k ω i * X k ω j - Sigma i j
  have hprod (k : Fin n) : AEMeasurable (fun ω => X k ω i * X k ω j) μ :=
    (((measurable_pi_apply i).comp (hXm k)).mul
      ((measurable_pi_apply j).comp (hXm k))).aemeasurable
  have hprodK (k : Fin n) :
      HasOrliczPsi1Bound (fun ω => X k ω i * X k ω j) μ (K ^ 2) := by
    simpa [pow_two] using HasOrliczPsi2Bound.mul
      (((measurable_pi_apply i).comp (hXm k)).aemeasurable)
      (((measurable_pi_apply j).comp (hXm k)).aemeasurable) (hK k i) (hK k j)
  have hZm : ∀ k, AEMeasurable (Z k) μ := fun k => (hprod k).sub_const _
  have hZind : iIndepFun Z μ :=
    hInd.comp (fun _ y => y i * y j - Sigma i j)
      (fun _ => ((measurable_pi_apply i).mul (measurable_pi_apply j)).sub_const _)
  have hZcenter : ∀ k, ∫ ω, Z k ω ∂μ = 0 := by
    intro k
    dsimp [Z]
    rw [integral_sub (integrable_of_hasOrliczPsi1Bound (hprod k) (hprodK k))
      (integrable_const _), hcov k i j]
    simp
  have hZK : ∀ k, HasOrliczPsi1Bound (Z k) μ (centeredPsi1Scale (K ^ 2)) := by
    intro k
    simpa [Z, hcov k i j] using psi1_centered (hprod k) (hprodK k)
  have htail := mean_bernstein hn hZm hZind hZcenter
    (centeredPsi1Scale_pos (sq_pos_of_pos hKpos)) hZK hr
  have heq (ω : Ω) : (∑ k, Z k ω) / (n : ℝ) =
      sampleSecondMoment X ω i j - Sigma i j := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simp only [Z, sampleSecondMoment, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [heq] at htail
  calc
    μ.real {ω | r < |sampleSecondMoment X ω i j - Sigma i j|} ≤
        μ.real {ω | r ≤ |sampleSecondMoment X ω i j - Sigma i j|} :=
      measureReal_mono (by
        intro ω h
        change r ≤ |sampleSecondMoment X ω i j - Sigma i j|
        exact le_of_lt h)
    _ ≤ _ := htail

theorem sampleMean_entry_tail {n p : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K s : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0) (hs : 0 ≤ s) (i : Fin p) :
    μ.real {ω | s < |sampleMean X ω i|} ≤
      bernsteinTail n (K / sqrt (log 2)) s := by
  have hm (k : Fin n) : AEMeasurable (fun ω => X k ω i) μ :=
    ((measurable_pi_apply i).comp (hXm k)).aemeasurable
  have hi := hInd.comp (fun _ y => y i) (fun _ => measurable_pi_apply i)
  have htail := mean_bernstein hn hm hi (fun k => hmean k i)
    (div_pos hKpos (sqrt_pos.mpr log_two_pos))
    (fun k => psi2_as_psi1 (hm k) (hK k i)) hs
  calc
    μ.real {ω | s < |sampleMean X ω i|} ≤ μ.real {ω | s ≤ |sampleMean X ω i|} :=
      measureReal_mono (by
        intro ω h
        change s ≤ |sampleMean X ω i|
        exact le_of_lt h)
    _ ≤ _ := htail

/-- Finite-sample concentration of the genuinely demeaned sample covariance. -/
theorem sampleCovariance_entry_failure_le {n p : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hXm : ∀ k, Measurable (X k)) (hInd : iIndepFun X μ)
    {K r s : ℝ} (hKpos : 0 < K)
    (hK : ∀ k i, HasOrliczPsi2Bound (fun ω => X k ω i) μ K)
    (hmean : ∀ k i, ∫ ω, X k ω i ∂μ = 0)
    (hcov : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = Sigma i j)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    μ.real {ω | ∃ i j, r + s ^ 2 < |sampleCovariance X ω i j - Sigma i j|} ≤
      (p : ℝ) ^ 2 * bernsteinTail n (centeredPsi1Scale (K ^ 2)) r +
      (p : ℝ) * bernsteinTail n (K / sqrt (log 2)) s := by
  let E : Set Ω := {ω | ∃ i j, r < |sampleSecondMoment X ω i j - Sigma i j|}
  let F : Set Ω := {ω | ∃ i, s < |sampleMean X ω i|}
  have hE : μ.real E ≤ (p : ℝ) ^ 2 * bernsteinTail n (centeredPsi1Scale (K ^ 2)) r := by
    have h := measureReal_exists_le (μ := μ)
      (fun i : Fin p => {ω | ∃ j, r < |sampleSecondMoment X ω i j - Sigma i j|})
      (fun i => measureReal_exists_le (μ := μ)
        (fun j : Fin p => {ω | r < |sampleSecondMoment X ω i j - Sigma i j|})
        (fun j => sampleSecondMoment_entry_tail hn X Sigma hXm hInd hKpos hK hcov hr i j))
    simpa [E, pow_two, mul_assoc] using h
  have hF : μ.real F ≤ (p : ℝ) * bernsteinTail n (K / sqrt (log 2)) s := by
    simpa [F] using measureReal_exists_le (μ := μ)
      (fun i : Fin p => {ω | s < |sampleMean X ω i|})
      (fun i => sampleMean_entry_tail hn X hXm hInd hKpos hK hmean hs i)
  have hsubset : {ω | ∃ i j, r + s ^ 2 < |sampleCovariance X ω i j - Sigma i j|}
      ⊆ E ∪ F := by
    intro ω hω
    by_contra hnot
    have he : ω ∉ E := fun he => hnot (Or.inl he)
    have hf : ω ∉ F := fun hf => hnot (Or.inr hf)
    obtain ⟨i, j, hij⟩ := hω
    exact (not_lt_of_ge (sampleCovariance_entry_bound hn X ω Sigma i j hs
      (le_of_not_gt fun h => he ⟨i, j, h⟩)
      (le_of_not_gt fun h => hf ⟨i, h⟩)
      (le_of_not_gt fun h => hf ⟨j, h⟩))) hij
  exact (measureReal_mono hsubset).trans ((measureReal_union_le E F).trans (add_le_add hE hF))

end PoetFormal
