import PoetFormal.BlockLaplaceProcess

/-! # Finite-partition tail comparison under alpha mixing

The next block is finite-valued. Split its tail event over its labels and
pay one alpha discrepancy per label. The past may have an arbitrary law.
This compares tail probabilities directly, without postulating independent
copies or paying an exponential supremum-norm error.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem alpha_event_discrepancy {m₁ m₂ : MeasurableSpace Ω} {A B : Set Ω}
    (hA : MeasurableSet[m₁] A) (hB : MeasurableSet[m₂] B) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ @Mixing.alphaMixCoeff Ω mΩ μ m₁ m₂ := by
  refine le_csSup ⟨1, ?_⟩ ⟨A, B, hA, hB, rfl⟩
  rintro z ⟨A', B', _, _, rfl⟩
  have h1 : (μ (A' ∩ B')).toReal ≤ 1 := measureReal_le_one
  have h2 : (μ A').toReal ≤ 1 := measureReal_le_one
  have h3 : (μ B').toReal ≤ 1 := measureReal_le_one
  have h4 : 0 ≤ (μ (A' ∩ B')).toReal := ENNReal.toReal_nonneg
  have h5 : 0 ≤ (μ A').toReal := ENNReal.toReal_nonneg
  have h6 : 0 ≤ (μ B').toReal := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith

def finitePartitionWeight {ι : Type*} (μ : Measure Ω) (J : Ω → ι) (j : ι) : ℝ :=
  μ.real {ω | J ω = j}

def finitePartitionLaplace {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (J : Ω → ι) (v : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j, Real.exp (t * v j) * finitePartitionWeight μ J j

theorem finitePartitionWeight_sum {ι : Type*} [Fintype ι] {J : Ω → ι}
    (hJ : ∀ j, MeasurableSet {ω | J ω = j}) :
    (∑ j, finitePartitionWeight μ J j) = 1 := by
  classical
  have h := sum_measureReal_preimage_singleton (μ := μ) (f := J) Finset.univ
    (fun j _ => hJ j)
  have hfiber (j : ι) : J ⁻¹' {j} = {ω | J ω = j} := by ext ω; simp
  simp_rw [hfiber] at h
  simpa only [finitePartitionWeight, Finset.coe_univ, Set.preimage_univ, probReal_univ] using h

omit [IsProbabilityMeasure μ] in
theorem finitePartitionLaplace_nonneg {ι : Type*} [Fintype ι]
    (J : Ω → ι) (v : ι → ℝ) (t : ℝ) : 0 ≤ finitePartitionLaplace μ J v t := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (Real.exp_nonneg _) measureReal_nonneg

theorem finitePartition_tail_split {ι : Type*} [Fintype ι]
    {m₁ m₂ : MeasurableSpace Ω} {U : Ω → ℝ} {J : Ω → ι}
    (hU : Measurable[m₁] U) (hJ : ∀ j, MeasurableSet[m₂] {ω | J ω = j})
    (v : ι → ℝ) (x : ℝ) {a : ℝ} (ha : @Mixing.alphaMixCoeff Ω mΩ μ m₁ m₂ ≤ a) :
    μ.real {ω | x ≤ U ω + v (J ω)} ≤
      (∑ j, μ.real {ω | x - v j ≤ U ω} * finitePartitionWeight μ J j) + Fintype.card ι * a := by
  classical
  have he : {ω | x ≤ U ω + v (J ω)} =
      ⋃ j, ({ω | x - v j ≤ U ω} ∩ {ω | J ω = j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨J ω, by linarith, rfl⟩
    · rintro ⟨j, h, hj⟩
      rw [hj]
      linarith
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ j, (μ.real {ω | x - v j ≤ U ω} * finitePartitionWeight μ J j + a) := by
      apply Finset.sum_le_sum
      intro j _
      have hA : MeasurableSet[m₁] {ω | x - v j ≤ U ω} := measurableSet_le measurable_const hU
      have h := (alpha_event_discrepancy hA (hJ j)).trans ha
      exact (sub_le_iff_le_add.mp ((le_abs_self _).trans h)).trans_eq (add_comm _ _)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem finitePartition_chernoff_step {ι : Type*} [Fintype ι]
    {m₁ m₂ : MeasurableSpace Ω} (hm₂ : m₂ ≤ mΩ)
    {U : Ω → ℝ} {J : Ω → ι} (hU : Measurable[m₁] U)
    (hJ : ∀ j, MeasurableSet[m₂] {ω | J ω = j})
    (v : ι → ℝ) {a t P E : ℝ} (ha : @Mixing.alphaMixCoeff Ω mΩ μ m₁ m₂ ≤ a)
    (hprior : ∀ y, μ.real {ω | y ≤ U ω} ≤ Real.exp (-t * y) * P + E) (x : ℝ) :
    μ.real {ω | x ≤ U ω + v (J ω)} ≤
      Real.exp (-t * x) * (P * finitePartitionLaplace μ J v t) + E + Fintype.card ι * a := by
  classical
  have hw := finitePartitionWeight_sum (μ := μ) (fun j => hm₂ _ (hJ j))
  apply (finitePartition_tail_split hU hJ v x ha).trans
  have hb : (∑ j, μ.real {ω | x - v j ≤ U ω} * finitePartitionWeight μ J j) ≤
      ∑ j, ((Real.exp (-t * (x - v j)) * P + E) * finitePartitionWeight μ J j) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (hprior _) measureReal_nonneg
  have he (j : ι) : (Real.exp (-t * (x - v j)) * P + E) * finitePartitionWeight μ J j =
      (Real.exp (-t * x) * P) * (Real.exp (t * v j) * finitePartitionWeight μ J j) +
        E * finitePartitionWeight μ J j := by
    rw [show -t * (x - v j) = -t * x + t * v j by ring, Real.exp_add]
    ring
  simp_rw [he] at hb
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one] at hb
  change (∑ j, μ.real {ω | x - v j ≤ U ω} * finitePartitionWeight μ J j) ≤
    Real.exp (-t * x) * P * finitePartitionLaplace μ J v t + E at hb
  exact (add_le_add hb (le_refl _)).trans_eq (by ring)

theorem finitePartition_zero_tail {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    μ.real {_ω : Ω | x ≤ (0 : ℝ)} ≤ Real.exp (-t * x) := by
  by_cases hx : x ≤ 0
  · have h : 1 ≤ Real.exp (-t * x) := Real.one_le_exp_iff.mpr (by nlinarith only [ht, hx])
    simpa only [hx, Set.ofPred_true, probReal_univ] using h
  · simp only [hx, Set.ofPred_false, measureReal_empty]
    exact (Real.exp_pos _).le

end
end PoetFormal
