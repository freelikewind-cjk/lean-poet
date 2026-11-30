import PoetFormal.DynamicMatrixFactorMoments
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! Independent Gaussian initial coordinates and innovations for the diagonal
MAR witness. The explicit product law also realizes the expectations of the
paper's ambient covariance matrices. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

abbrev GaussianSeedIndex := Option ℕ × Fin 4
abbrev GaussianSeedPath := GaussianSeedIndex → ℝ

def seedVariance (j : GaussianSeedIndex) : ℝ :=
  match j.1 with
  | none => stationaryVariance j.2
  | some _ => innovationVariance j.2

theorem seedVariance_pos (j : GaussianSeedIndex) : 0 < seedVariance j := by
  rcases j with ⟨t, s⟩
  cases t with
  | none => exact stationaryVariance_pos s
  | some _ =>
    fin_cases s <;> norm_num [seedVariance, innovationVariance]

def seedMarginal (j : GaussianSeedIndex) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (seedVariance j))

instance (j : GaussianSeedIndex) : IsProbabilityMeasure (seedMarginal j) := by
  unfold seedMarginal
  infer_instance

def gaussianSeedLaw : Measure GaussianSeedPath := Measure.infinitePi seedMarginal

instance : IsProbabilityMeasure gaussianSeedLaw := by
  unfold gaussianSeedLaw
  infer_instance

theorem seedGaussianLaw (j : GaussianSeedIndex) :
    gaussianSeedLaw.map (fun ω => ω j) = seedMarginal j :=
  Measure.infinitePi_map_eval seedMarginal j

theorem seedIndependence :
    iIndepFun (fun j (ω : GaussianSeedPath) => ω j) gaussianSeedLaw :=
  iIndepFun_infinitePi (X := fun _ x => x) (by fun_prop)

theorem seedMean (j : GaussianSeedIndex) : ∫ ω, ω j ∂gaussianSeedLaw = 0 := by
  rw [← integral_id_gaussianReal (μ := 0) (v := Real.toNNReal (seedVariance j))]
  change (∫ ω, ω j ∂gaussianSeedLaw) = ∫ x, x ∂seedMarginal j
  rw [← seedGaussianLaw j, integral_map (measurable_pi_apply j).aemeasurable]
  fun_prop

theorem seedSecondMoment (i j : GaussianSeedIndex) :
    (∫ ω, ω i * ω j ∂gaussianSeedLaw) = if j = i then seedVariance i else 0 := by
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal (seedVariance i))
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at hvar
    simp only [integral_id_gaussianReal, sub_zero, Real.coe_toNNReal _ (seedVariance_pos i).le] at hvar
    have hsq : (∫ x : ℝ, x * x ∂seedMarginal i) = seedVariance i := by
      simpa only [seedMarginal, ← pow_two] using hvar
    rw [← hsq, ← seedGaussianLaw i, integral_map (measurable_pi_apply i).aemeasurable]
    fun_prop
  · simp only [h, ite_false]
    have h' := (seedIndependence.indepFun (Ne.symm h)).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    simpa only [seedMean, mul_zero] using h'

theorem seed_memLp_two (j : GaussianSeedIndex) :
    MemLp (fun ω => ω j) 2 gaussianSeedLaw := by
  have h : MemLp id 2 (gaussianSeedLaw.map (fun ω => ω j)) := by
    rw [seedGaussianLaw]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  exact h.comp_of_map (measurable_pi_apply j).aemeasurable

theorem seedProduct_integrable (i j : GaussianSeedIndex) :
    Integrable (fun ω => ω i * ω j) gaussianSeedLaw := by
  exact ((seed_memLp_two i).fun_mul (seed_memLp_two j) : MemLp _ 1 _).integrable le_rfl

/-- The stationary initialization and each future innovation are functions
of different coordinates of the explicit probability law. -/
def gaussianFactor : ℕ → Fin 4 → GaussianSeedPath → ℝ
  | 0, i, ω => ω (none, i)
  | t + 1, i, ω => autoregression i * gaussianFactor t i ω + ω (some t, i)

theorem gaussianFactor_matrix_recursion (t : ℕ) (ω : GaussianSeedPath) :
    factorMatrix (fun i => gaussianFactor (t+1) i ω) =
      predictorMatrix (fun i => gaussianFactor t i ω) + factorMatrix (fun i => ω (some t, i)) := by
  rw [predictorMatrix_eq]
  rfl

theorem gaussianFactor_at_zero_second (i j : Fin 4) :
    (∫ ω, gaussianFactor 0 i ω * gaussianFactor 0 j ω ∂gaussianSeedLaw) =
      stationarySecondMoment i j := by
  rw [show (fun ω => gaussianFactor 0 i ω * gaussianFactor 0 j ω) =
    (fun ω => ω (none,i) * ω (none,j)) from rfl,
    seedSecondMoment]
  simp [stationarySecondMoment, seedVariance]

theorem gaussianInnovation_second (t : ℕ) (i j : Fin 4) :
    (∫ ω, ω (some t, i) * ω (some t, j) ∂gaussianSeedLaw) =
      innovationSecondMoment i j := by
  rw [seedSecondMoment]
  simp [innovationSecondMoment, seedVariance]

theorem gaussianFactor_memLp_two (t : ℕ) (i : Fin 4) :
    MemLp (gaussianFactor t i) 2 gaussianSeedLaw := by
  induction t with
  | zero => exact seed_memLp_two (none, i)
  | succ t ih => exact (ih.const_mul (autoregression i)).add (seed_memLp_two (some t, i))

theorem gaussianFactor_orthogonal_future (n t : ℕ) (hnt : n ≤ t) (i j : Fin 4) :
    (∫ ω, gaussianFactor n i ω * ω (some t, j) ∂gaussianSeedLaw) = 0 := by
  induction n with
  | zero =>
      change (∫ ω, ω (none, i) * ω (some t, j) ∂gaussianSeedLaw) = 0
      rw [seedSecondMoment]
      simp
  | succ n ih =>
      have hlt : n < t := hnt
      have hA : Integrable (fun ω => gaussianFactor n i ω * ω (some t, j)) gaussianSeedLaw :=
        ((gaussianFactor_memLp_two n i).fun_mul (seed_memLp_two (some t,j)) :
          MemLp _ 1 _).integrable le_rfl
      have hterm : (fun ω => gaussianFactor (n+1) i ω * ω (some t,j)) =
          fun ω => autoregression i * (gaussianFactor n i ω * ω (some t,j)) +
            ω (some n,i) * ω (some t,j) := by
        funext ω
        simp only [gaussianFactor]
        ring
      rw [hterm, integral_add (hA.const_mul _) (seedProduct_integrable _ _), integral_const_mul,
        ih hlt.le, seedSecondMoment]
      have hneq : (some t, j) ≠ ((some n,i) : GaussianSeedIndex) := by
        intro eq
        have he := congrArg Prod.fst eq
        exact hlt.ne (Option.some_injective _ he).symm
      simp only [hneq, ite_false, mul_zero, add_zero]

theorem gaussianFactor_second (t : ℕ) (i j : Fin 4) :
    (∫ ω, gaussianFactor t i ω * gaussianFactor t j ω ∂gaussianSeedLaw) =
      stationarySecondMoment i j := by
  induction t with
  | zero => exact gaussianFactor_at_zero_second i j
  | succ t ih =>
      have hstep := secondMoment_diagonal_recursion gaussianSeedLaw
        (gaussianFactor t) (gaussianFactor (t+1)) (fun k ω => ω (some t,k))
        (fun _ => Filter.Eventually.of_forall fun _ => rfl)
        (gaussianFactor_orthogonal_future t t le_rfl) (gaussianInnovation_second t)
        (fun s u => ((gaussianFactor_memLp_two t s).fun_mul (gaussianFactor_memLp_two t u) :
          MemLp _ 1 _).integrable le_rfl)
        (fun s u => ((gaussianFactor_memLp_two t s).fun_mul (seed_memLp_two (some t,u)) :
          MemLp _ 1 _).integrable le_rfl)
        (fun s u => seedProduct_integrable (some t,s) (some t,u)) i j
      rw [hstep, ih]
      exact stationarySecondMoment_fixedPoint i j

/-- An explicit Gaussian witness for the population ordering in Remark 8,
with the expectations taken over a probability law rather than prescribed
as matrix entries. -/
theorem paperRemark8_gaussian_population_witness (t : ℕ) (appendixConvention : Bool) :
    ¬ (paperExpectedSandwich gaussianSeedLaw true appendixConvention (gaussianFactor t) -
        paperExpectedSandwich gaussianSeedLaw false false (gaussianFactor t)).PosSemidef := by
  exact paperRemark8_expected_order_false gaussianSeedLaw (gaussianFactor t)
    (fun i j => ((gaussianFactor_memLp_two t i).fun_mul (gaussianFactor_memLp_two t j) :
      MemLp _ 1 _).integrable le_rfl)
    (gaussianFactor_second t) appendixConvention

end

end PoetFormal.DynamicMatrixFactor
