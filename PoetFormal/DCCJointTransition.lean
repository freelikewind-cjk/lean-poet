import PoetFormal.DCCFullObservedCovariance
import Mathlib.Topology.MetricSpace.Contracting

/-! A finite-support innovation kernel for one step of the full original
DCC recursion. The first two coordinates use the original bivariate law.
The other coordinates share a new scalar innovation and independent signs. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace PoetFormal.DCC

noncomputable section

abbrev BiasInnovationSeed := Bool × Bool × Bool

private abbrev baseWeight : ℝ := 17/24
private abbrev shockWeight : ℝ := 7/24

def biasInnovationTransitionWeight (h : Bool) (s : BiasInnovationSeed) : ℝ :=
  (1 + (10625/32256 + (175/576 : ℝ) * biasSign h) * biasSign s.1) / 8

theorem biasInnovationTransitionWeight_nonneg (h : Bool) (s : BiasInnovationSeed) :
    0 ≤ biasInnovationTransitionWeight h s := by
  cases h <;> cases b : s.1 <;> norm_num [biasInnovationTransitionWeight, biasSign, b]

def biasInnovationTransitionMean (h : Bool) (g : BiasInnovationSeed → ℝ) : ℝ :=
  ∑ s, biasInnovationTransitionWeight h s * g s

theorem biasInnovationTransitionMean_one (h : Bool) :
    biasInnovationTransitionMean h (fun _ => 1) = 1 := by
  cases h <;> norm_num [biasInnovationTransitionMean, biasInnovationTransitionWeight,
    BiasInnovationSeed, Fintype.sum_prod_type, Fintype.sum_bool, biasSign]

private def pairShock (s : BiasInnovationSeed) : Fin 2 → ℝ :=
  biasInnovation s.1 s.2.1 s.2.2

theorem biasInnovationTransitionMean_zero (h : Bool) (i : Fin 2) :
    biasInnovationTransitionMean h (fun s => pairShock s i) = 0 := by
  cases h <;> fin_cases i <;>
    norm_num [biasInnovationTransitionMean, biasInnovationTransitionWeight,
      BiasInnovationSeed, Fintype.sum_prod_type, Fintype.sum_bool, pairShock,
      biasInnovation, biasAmplitude, biasSign]

theorem biasInnovationTransitionMean_second (last : BiasInnovationSeed) (i j : Fin 2) :
    biasInnovationTransitionMean last.1 (fun s => pairShock s i * pairShock s j) =
      biasDccCorrelation (1/8) last.1 last.2.1 last.2.2 i j := by
  fin_cases i <;> fin_cases j
  · rw [biasDccCorrelation_diagonal]
    cases h : last.1 <;> norm_num [biasInnovationTransitionMean, biasInnovationTransitionWeight,
      BiasInnovationSeed, Fintype.sum_prod_type, Fintype.sum_bool, pairShock,
      biasInnovation, biasAmplitude, biasSign, h]
  · change _ = biasDccCorrelation (1/8) last.1 last.2.1 last.2.2 (0 : Fin 2) (1 : Fin 2)
    rw [(biasDccCorrelation_cross (1/8) last.1 last.2.1 last.2.2).1]
    cases h : last.1 <;> norm_num [biasInnovationTransitionMean, biasInnovationTransitionWeight,
      BiasInnovationSeed, Fintype.sum_prod_type, Fintype.sum_bool, pairShock,
      biasInnovation, biasAmplitude, biasSign, h]
  · change _ = biasDccCorrelation (1/8) last.1 last.2.1 last.2.2 (1 : Fin 2) (0 : Fin 2)
    rw [(biasDccCorrelation_cross (1/8) last.1 last.2.1 last.2.2).2]
    cases h : last.1 <;> norm_num [biasInnovationTransitionMean, biasInnovationTransitionWeight,
      BiasInnovationSeed, Fintype.sum_prod_type, Fintype.sum_bool, pairShock,
      biasInnovation, biasAmplitude, biasSign, h]
  · rw [biasDccCorrelation_diagonal]
    cases h : last.1 <;> norm_num [biasInnovationTransitionMean, biasInnovationTransitionWeight,
      BiasInnovationSeed, Fintype.sum_prod_type, Fintype.sum_bool, pairShock,
      biasInnovation, biasAmplitude, biasSign, h]

private def pairRaw (last : BiasInnovationSeed) : Matrix (Fin 2) (Fin 2) ℝ :=
  biasDccRaw (1/8) last.1 last.2.1 last.2.2

private def pairScale (last : BiasInnovationSeed) (i : Fin 2) : ℝ :=
  Real.sqrt (pairRaw last i i)

private def pairRawDraw (last s : BiasInnovationSeed) (i : Fin 2) : ℝ :=
  pairScale last i * pairShock s i

private theorem pairStepMean_add (h : Bool) (f g : BiasInnovationSeed → ℝ) :
    biasInnovationTransitionMean h (fun s => f s + g s) =
      biasInnovationTransitionMean h f + biasInnovationTransitionMean h g := by
  simp [biasInnovationTransitionMean, mul_add, Finset.sum_add_distrib]

private theorem pairStepMean_mul (h : Bool) (c : ℝ) (f : BiasInnovationSeed → ℝ) :
    biasInnovationTransitionMean h (fun s => c * f s) = c * biasInnovationTransitionMean h f := by
  unfold biasInnovationTransitionMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem pairStepMean_sum {ι : Type*} [Fintype ι] (h : Bool) (F : ι → BiasInnovationSeed → ℝ) :
    biasInnovationTransitionMean h (fun s => ∑ i, F i s) = ∑ i, biasInnovationTransitionMean h (F i) := by
  unfold biasInnovationTransitionMean
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem pairRawDraw_mean (last : BiasInnovationSeed) (i : Fin 2) :
    biasInnovationTransitionMean last.1 (fun s => pairRawDraw last s i) = 0 := by
  rw [show (fun s => pairRawDraw last s i) = (fun s => pairScale last i * pairShock s i) from rfl,
    pairStepMean_mul, biasInnovationTransitionMean_zero, mul_zero]

private theorem pairRawDraw_second (last : BiasInnovationSeed) (i j : Fin 2) :
    biasInnovationTransitionMean last.1 (fun s => pairRawDraw last s i * pairRawDraw last s j) =
      pairRaw last i j := by
  simp_rw [pairRawDraw, show ∀ x y z w : ℝ, (x*y)*(z*w) = (x*z)*(y*w) from fun x y z w => by ring]
  rw [pairStepMean_mul, biasInnovationTransitionMean_second]
  have hi : pairScale last i ≠ 0 := (Real.sqrt_pos.2
    (biasDccRaw_diagonal_pos (1/8) last.1 last.2.1 last.2.2 i)).ne'
  have hj : pairScale last j ≠ 0 := (Real.sqrt_pos.2
    (biasDccRaw_diagonal_pos (1/8) last.1 last.2.1 last.2.2 j)).ne'
  change pairScale last i * pairScale last j * conditionalCovariance (fun _ => 1)
    (pairRaw last) i j = pairRaw last i j
  simp only [conditionalCovariance, diagonalScale, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change pairScale last i * pairScale last j *
    (1 / pairScale last i * pairRaw last i j * (1 / pairScale last j)) = _
  field_simp

private def pairPrecisionVector (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(64/63 : ℝ) * (v 0 - v 1 / 8), (64/63 : ℝ) * (v 1 - v 0 / 8)]

private theorem pairPrecisionVector_cancel (v : Fin 2 → ℝ) :
    biasDccTarget (1/8) *ᵥ pairPrecisionVector v = v := by
  ext i
  fin_cases i <;>
    norm_num [biasDccTarget, pairPrecisionVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private def pairEnergy (last : BiasInnovationSeed) : ℝ :=
  pairShock last ⬝ᵥ pairPrecisionVector (pairShock last)

private theorem pairEnergy_nonneg (last : BiasInnovationSeed) : 0 ≤ pairEnergy last := by
  unfold pairEnergy
  simp only [dotProduct, Fin.sum_univ_two, pairPrecisionVector, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  nlinarith [sq_nonneg (pairShock last 0 - pairShock last 1), sq_nonneg (pairShock last 0),
    sq_nonneg (pairShock last 1)]

private def pairRegression (last : BiasInnovationSeed) : Fin 2 → ℝ :=
  (shockWeight / (baseWeight + shockWeight * pairEnergy last)) • pairPrecisionVector (pairShock last)

private def commonRemainder (last : BiasInnovationSeed) : ℝ :=
  shockWeight * baseWeight / (baseWeight + shockWeight * pairEnergy last)

private theorem commonRemainder_nonneg (last : BiasInnovationSeed) : 0 ≤ commonRemainder last := by
  have hk := pairEnergy_nonneg last
  unfold commonRemainder
  positivity

private theorem pairRaw_mul_regression (last : BiasInnovationSeed) :
    pairRaw last *ᵥ pairRegression last = shockWeight • pairShock last := by
  let v := pairShock last
  let u := pairPrecisionVector v
  have hDen : (baseWeight + shockWeight * pairEnergy last) ≠ 0 := by
    have hk := pairEnergy_nonneg last
    positivity
  have hu : biasDccTarget (1/8) *ᵥ u = v := pairPrecisionVector_cancel v
  change (baseWeight • biasDccTarget (1/8) + shockWeight • Matrix.vecMulVec v v) *ᵥ
    ((shockWeight / (baseWeight + shockWeight * pairEnergy last)) • u) = shockWeight • v
  rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hu,
    Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  change (shockWeight / (baseWeight + shockWeight * pairEnergy last)) * (baseWeight * v i + shockWeight * (v i * pairEnergy last)) = shockWeight * v i
  rw [show baseWeight * v i + shockWeight * (v i * pairEnergy last) =
    (baseWeight + shockWeight * pairEnergy last) * v i from by ring,
    ← mul_assoc, div_mul_cancel₀ _ hDen]

private def fittedCommon (last s : BiasInnovationSeed) : ℝ :=
  pairRegression last ⬝ᵥ pairRawDraw last s

private theorem fittedCommon_mean (last : BiasInnovationSeed) :
    biasInnovationTransitionMean last.1 (fittedCommon last) = 0 := by
  unfold fittedCommon dotProduct
  rw [pairStepMean_sum]
  simp only [pairStepMean_mul, pairRawDraw_mean, mul_zero, Finset.sum_const_zero]

private theorem pair_fittedCommon_second (last : BiasInnovationSeed) (i : Fin 2) :
    biasInnovationTransitionMean last.1 (fun s => pairRawDraw last s i * fittedCommon last s) =
      shockWeight * pairShock last i := by
  have he (s : BiasInnovationSeed) : pairRawDraw last s i * fittedCommon last s =
      ∑ j, pairRegression last j * (pairRawDraw last s i * pairRawDraw last s j) := by
    unfold fittedCommon dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [pairStepMean_sum]
  simp only [pairStepMean_mul, pairRawDraw_second]
  have h := congrFun (pairRaw_mul_regression last) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simpa only [mul_comm (pairRegression last _)] using h

private theorem fittedCommon_second_add_remainder (last : BiasInnovationSeed) :
    biasInnovationTransitionMean last.1 (fun s => (fittedCommon last s)^2) +
      commonRemainder last = shockWeight := by
  simp_rw [pow_two, show ∀ s, fittedCommon last s * fittedCommon last s =
      ∑ i, pairRegression last i * (pairRawDraw last s i * fittedCommon last s) from fun s => by
        unfold fittedCommon dotProduct
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring]
  rw [pairStepMean_sum]
  simp_rw [pairStepMean_mul, pair_fittedCommon_second]
  have hn : (baseWeight + shockWeight * pairEnergy last) ≠ 0 := by
    have hk := pairEnergy_nonneg last
    positivity
  have h : (∑ i, pairRegression last i * (shockWeight * pairShock last i)) =
      (shockWeight / (baseWeight + shockWeight * pairEnergy last)) * shockWeight * pairEnergy last := by
    unfold pairEnergy dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pairRegression, Pi.smul_apply, smul_eq_mul, pairEnergy, dotProduct]
    ring
  rw [h]
  unfold commonRemainder
  calc
    _ = shockWeight * (baseWeight + shockWeight * pairEnergy last) /
        (baseWeight + shockWeight * pairEnergy last) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      congr 1
      ring
    _ = _ := mul_div_cancel_right₀ _ hn

private theorem reset_add {n : ℕ} (f g : SignState n → ℝ) :
    uniformReset (fun s => f s + g s) = uniformReset f + uniformReset g := by
  simp [uniformReset, Finset.sum_add_distrib, add_div]

private theorem reset_mul {n : ℕ} (c : ℝ) (f : SignState n → ℝ) :
    uniformReset (fun s => c * f s) = c * uniformReset f := by
  unfold uniformReset
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem reset_sum {n : ℕ} {ι : Type*} [Fintype ι] (F : ι → SignState n → ℝ) :
    uniformReset (fun s => ∑ i, F i s) = ∑ i, uniformReset (F i) := by
  unfold uniformReset
  rw [Finset.sum_comm, Finset.sum_div]

private def signLinear {n : ℕ} (u : Fin n → ℝ) (ξ : SignState n) : ℝ :=
  ∑ i, u i * signVector ξ i

private theorem signLinear_mean {n : ℕ} (u : Fin n → ℝ) :
    uniformReset (signLinear u) = 0 := by
  unfold signLinear
  rw [reset_sum]
  simp only [reset_mul, uniformReset_mean, mul_zero, Finset.sum_const_zero]

private theorem signLinear_second {n : ℕ} (u v : Fin n → ℝ) :
    uniformReset (fun s => signLinear u s * signLinear v s) = u ⬝ᵥ v := by
  have h (s : SignState n) : signLinear u s * signLinear v s =
      ∑ i, ∑ j, (u i * v j) * (signVector s i * signVector s j) := by
    unfold signLinear
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h, reset_sum, reset_mul, uniformReset_second]
  simp [dotProduct, Matrix.one_apply, mul_ite]

private theorem reset_affine_mean {n : ℕ} (c : ℝ) (u : Fin n → ℝ) :
    uniformReset (fun s => c + signLinear u s) = c := by
  rw [reset_add, signLinear_mean, add_zero]
  simpa only [mul_one, uniformReset_one] using
    (reset_mul (n := n) c (fun _ => 1))

private theorem reset_affine_second {n : ℕ} (c d : ℝ) (u v : Fin n → ℝ) :
    uniformReset (fun s => (c + signLinear u s) * (d + signLinear v s)) =
      c*d + u ⬝ᵥ v := by
  simp_rw [add_mul, mul_add, mul_comm (signLinear u _) d, reset_add, reset_mul,
    signLinear_mean, signLinear_second, mul_zero, add_zero, zero_add]
  have hd : uniformReset (N := n) (fun _ => d) = d := by
    simpa only [mul_one, uniformReset_one] using (reset_mul (n := n) d (fun _ => 1))
  rw [hd]

private def extraCoefficients {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i : Fin d) :
    Fin (d+1) → ℝ :=
  Fin.cases (v i * Real.sqrt (commonRemainder last))
    (fun j => if j = i then Real.sqrt baseWeight else 0)

private theorem extraCoefficients_inner {d : ℕ} (last : BiasInnovationSeed)
    (v : Fin d → ℝ) (i j : Fin d) :
    extraCoefficients last v i ⬝ᵥ extraCoefficients last v j =
      v i * v j * commonRemainder last + baseWeight * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp only [extraCoefficients, Fin.cases_zero, Fin.cases_succ]
  have hCommon : (v i * Real.sqrt (commonRemainder last)) *
      (v j * Real.sqrt (commonRemainder last)) = v i*v j*commonRemainder last := by
    rw [show ∀ x y z : ℝ, (x*z)*(y*z) = x*y*z^2 from fun x y z => by ring,
      Real.sq_sqrt (commonRemainder_nonneg last)]
  rw [hCommon]
  congr 1
  by_cases hij : i = j
  · subst j
    simp only [Matrix.one_apply_eq, mul_one]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, Real.mul_self_sqrt (show 0 ≤ baseWeight by norm_num)]
    · intro k _ hk
      simp [hk]
    · simp
  · have hZero (k : Fin d) :
        (if k = i then Real.sqrt baseWeight else 0) * (if k = j then Real.sqrt baseWeight else 0) = 0 := by
      by_cases hk : k = i
      · subst k
        simp [hij]
      · simp [hk]
    simp only [hZero, Finset.sum_const_zero, Matrix.one_apply_ne hij, mul_zero]

private def extraRawDraw {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ)
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) (i : Fin d) : ℝ :=
  v i * fittedCommon last s + signLinear (extraCoefficients last v i) ξ

def fullBiasTransitionMean {d : ℕ} (last : BiasInnovationSeed)
    (g : BiasInnovationSeed → SignState (d+1) → ℝ) : ℝ :=
  biasInnovationTransitionMean last.1 (fun s => uniformReset (g s))

theorem fullBiasTransitionMean_nonneg {d : ℕ} (last : BiasInnovationSeed)
    (g : BiasInnovationSeed → SignState (d+1) → ℝ) (hg : ∀ s ξ, 0 ≤ g s ξ) :
    0 ≤ fullBiasTransitionMean last g := by
  unfold fullBiasTransitionMean biasInnovationTransitionMean uniformReset
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (biasInnovationTransitionWeight_nonneg last.1 s)
      (div_nonneg (Finset.sum_nonneg fun ξ _ => hg s ξ) (Nat.cast_nonneg _))

theorem fullBiasTransitionMean_one {d : ℕ} (last : BiasInnovationSeed) :
    fullBiasTransitionMean (d := d) last (fun _ _ => 1) = 1 := by
  simp [fullBiasTransitionMean, uniformReset_one, biasInnovationTransitionMean_one]

private def pairTransitionLaw (h : Bool) : Measure BiasInnovationSeed :=
  ∑ s, ENNReal.ofReal (biasInnovationTransitionWeight h s) • Measure.dirac s

private instance (h : Bool) : IsProbabilityMeasure (pairTransitionLaw h) where
  measure_univ := by
    have hSum : (∑ s, biasInnovationTransitionWeight h s) = 1 := by
      simpa only [biasInnovationTransitionMean, mul_one] using biasInnovationTransitionMean_one h
    rw [pairTransitionLaw, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => biasInnovationTransitionWeight_nonneg h s), hSum,
      ENNReal.ofReal_one]

private theorem pairTransitionLaw_integral (h : Bool) (g : BiasInnovationSeed → ℝ) :
    (∫ s, g s ∂pairTransitionLaw h) = biasInnovationTransitionMean h g := by
  rw [pairTransitionLaw, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (biasInnovationTransitionWeight_nonneg h _), smul_eq_mul]
    rfl
  · intro s _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

def fullBiasTransitionLaw (d : ℕ) (last : BiasInnovationSeed) :
    Measure (BiasInnovationSeed × SignState (d+1)) :=
  (pairTransitionLaw last.1).prod (uniformOn (Set.univ : Set (SignState (d+1))))

instance (d : ℕ) (last : BiasInnovationSeed) : IsProbabilityMeasure (fullBiasTransitionLaw d last) := by
  unfold fullBiasTransitionLaw
  infer_instance

theorem fullBiasTransitionLaw_integral {d : ℕ} (last : BiasInnovationSeed)
    (g : BiasInnovationSeed → SignState (d+1) → ℝ) :
    (∫ u, g u.1 u.2 ∂fullBiasTransitionLaw d last) = fullBiasTransitionMean last g := by
  rw [fullBiasTransitionLaw, integral_prod _ Integrable.of_finite]
  simp_rw [uniformOn_integral_real]
  rw [pairTransitionLaw_integral]
  rfl

theorem fullBiasTransitionMean_pair {d : ℕ} (last : BiasInnovationSeed) (g : BiasInnovationSeed → ℝ) :
    fullBiasTransitionMean (d := d) last (fun s _ => g s) = biasInnovationTransitionMean last.1 g := by
  apply congrArg (biasInnovationTransitionMean last.1)
  funext s
  simpa only [mul_one, uniformReset_one] using (reset_mul (n := d+1) (g s) (fun _ => 1))

def fullBiasRawDraw {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ)
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) : (Fin 2 ⊕ Fin d) → ℝ :=
  Sum.elim (pairRawDraw last s) (extraRawDraw last v s ξ)

/-- The sparse positive target used in the full recursion is the pair
target and an identity on all remaining coordinates. -/
def fullBiasTarget (d : ℕ) : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (biasDccTarget (1/8)) 0 0 1

theorem fullBiasTarget_posDef (d : ℕ) : (fullBiasTarget d).PosDef := by
  let p : Fin 2 ⊕ Fin d → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  let q : Fin 2 ⊕ Fin d → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have he : fullBiasTarget d = (7/8 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ) +
      ((1/8 : ℝ) • Matrix.vecMulVec p p + (1/8 : ℝ) • Matrix.diagonal q) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        norm_num [fullBiasTarget, biasDccTarget, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Matrix.diagonal_apply, Matrix.one_apply, p, q]
    · simp [fullBiasTarget, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, p, q]
    · simp [fullBiasTarget, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, p, q]
    · by_cases h : i = j
      · subst j
        norm_num [fullBiasTarget, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Matrix.diagonal_apply, Matrix.one_apply, p, q]
      · simp [fullBiasTarget, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, p, q, h]
  have hp : (Matrix.vecMulVec p p).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star p
  have hq : (Matrix.diagonal q).PosSemidef := Matrix.PosSemidef.diagonal (by
    intro i
    cases i <;> simp [q])
  rw [he]
  exact (Matrix.PosDef.one.smul (by norm_num)).add_posSemidef
    ((hp.smul (by norm_num)).add (hq.smul (by norm_num)))

def fullBiasRawState {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) :
    Matrix (Fin 2 ⊕ Fin d) (Fin 2 ⊕ Fin d) ℝ :=
  baseWeight • fullBiasTarget d + shockWeight • Matrix.vecMulVec (Sum.elim (pairShock last) v) (Sum.elim (pairShock last) v)

theorem fullBiasRawState_posDef {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) :
    (fullBiasRawState last v).PosDef := by
  let p : Fin 2 ⊕ Fin d → ℝ := Sum.elim (pairShock last) v
  have hp : (Matrix.vecMulVec p p).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star p
  exact ((fullBiasTarget_posDef d).smul (by norm_num)).add_posSemidef (hp.smul (by norm_num))

private theorem fullBiasRawState_pair {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i j : Fin 2) :
    fullBiasRawState last v (Sum.inl i) (Sum.inl j) = pairRaw last i j := rfl

private theorem fullBiasRawState_extra {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i j : Fin d) :
    fullBiasRawState last v (Sum.inr i) (Sum.inr j) =
      baseWeight * (1 : Matrix (Fin d) (Fin d) ℝ) i j + shockWeight * (v i * v j) := rfl

private theorem fullBiasRawState_cross {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i : Fin 2) (j : Fin d) :
    fullBiasRawState last v (Sum.inl i) (Sum.inr j) = shockWeight * (pairShock last i * v j) ∧
    fullBiasRawState last v (Sum.inr j) (Sum.inl i) = shockWeight * (v j * pairShock last i) := by
  simp [fullBiasRawState, fullBiasTarget, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]

theorem fullBiasRawDraw_mean {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i : Fin 2 ⊕ Fin d) :
    fullBiasTransitionMean last (fun s ξ => fullBiasRawDraw last v s ξ i) = 0 := by
  cases i with
  | inl i => rw [show (fun s ξ => fullBiasRawDraw last v s ξ (Sum.inl i)) =
      (fun s _ => pairRawDraw last s i) from rfl, fullBiasTransitionMean_pair, pairRawDraw_mean]
  | inr i =>
    change biasInnovationTransitionMean last.1 (fun s => uniformReset (fun ξ =>
      v i * fittedCommon last s + signLinear (extraCoefficients last v i) ξ)) = _
    simp only [reset_affine_mean, pairStepMean_mul, fittedCommon_mean, mul_zero]

private theorem fullBiasRawDraw_cross {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i : Fin 2) (j : Fin d) :
    fullBiasTransitionMean last (fun s ξ =>
      fullBiasRawDraw last v s ξ (Sum.inl i) * fullBiasRawDraw last v s ξ (Sum.inr j)) =
      shockWeight * (pairShock last i * v j) := by
  change biasInnovationTransitionMean last.1 (fun s => uniformReset (fun ξ =>
    pairRawDraw last s i * (v j * fittedCommon last s + signLinear (extraCoefficients last v j) ξ))) = _
  simp only [reset_mul, reset_affine_mean]
  simp_rw [show ∀ x y z : ℝ, x*(y*z) = y*(x*z) from fun x y z => by ring]
  rw [pairStepMean_mul, pair_fittedCommon_second]
  ring

private theorem fullBiasRawDraw_extra_second {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i j : Fin d) :
    fullBiasTransitionMean last (fun s ξ =>
      fullBiasRawDraw last v s ξ (Sum.inr i) * fullBiasRawDraw last v s ξ (Sum.inr j)) =
      fullBiasRawState last v (Sum.inr i) (Sum.inr j) := by
  change biasInnovationTransitionMean last.1 (fun s => uniformReset (fun ξ =>
    (v i * fittedCommon last s + signLinear (extraCoefficients last v i) ξ) *
    (v j * fittedCommon last s + signLinear (extraCoefficients last v j) ξ))) = _
  simp only [reset_affine_second, extraCoefficients_inner, fullBiasRawState_extra]
  simp_rw [show ∀ x y z : ℝ, (x*z)*(y*z) = x*y*z^2 from fun x y z => by ring]
  rw [pairStepMean_add, pairStepMean_mul]
  let c : ℝ := v i * v j * commonRemainder last + baseWeight * (1 : Matrix (Fin d) (Fin d) ℝ) i j
  have hc : biasInnovationTransitionMean last.1 (fun _ => c) = c := by
    simpa only [mul_one, biasInnovationTransitionMean_one] using (pairStepMean_mul last.1 c (fun _ => 1))
  change v i * v j * biasInnovationTransitionMean last.1
      (fun s => fittedCommon last s ^ 2) + biasInnovationTransitionMean last.1 (fun _ => c) = _
  rw [hc]
  unfold c
  linear_combination (v i * v j) * fittedCommon_second_add_remainder last

/-- All cross-coordinate moments of the joint draw match the full
unnormalized original-DCC update with persistence zero. -/
theorem fullBiasRawDraw_second {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) (i j : Fin 2 ⊕ Fin d) :
    fullBiasTransitionMean last (fun s ξ =>
      fullBiasRawDraw last v s ξ i * fullBiasRawDraw last v s ξ j) = fullBiasRawState last v i j := by
  rcases i with i | i <;> rcases j with j | j
  · rw [fullBiasRawState_pair,
      show (fun s ξ => fullBiasRawDraw last v s ξ (Sum.inl i) * fullBiasRawDraw last v s ξ (Sum.inl j)) =
        (fun s _ => pairRawDraw last s i * pairRawDraw last s j) from rfl,
      fullBiasTransitionMean_pair, pairRawDraw_second]
  · exact (fullBiasRawDraw_cross last v i j).trans (fullBiasRawState_cross last v i j).1.symm
  · simp_rw [mul_comm (fullBiasRawDraw last v _ _ (Sum.inr i)), fullBiasRawDraw_cross]
    rw [(fullBiasRawState_cross last v j i).2]
    ring
  · exact fullBiasRawDraw_extra_second last v i j

def fullBiasShockDraw {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ)
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) (i : Fin 2 ⊕ Fin d) : ℝ :=
  fullBiasRawDraw last v s ξ i / Real.sqrt (fullBiasRawState last v i i)

theorem fullBiasShockDraw_preserves_pair {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ)
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) (i : Fin 2) :
    fullBiasShockDraw last v s ξ (Sum.inl i) = pairShock s i := by
  change pairScale last i * pairShock s i / Real.sqrt (fullBiasRawState last v (Sum.inl i) (Sum.inl i)) = _
  rw [fullBiasRawState_pair]
  change pairScale last i * pairShock s i / pairScale last i = _
  have hi : pairScale last i ≠ 0 := (Real.sqrt_pos.2
    (biasDccRaw_diagonal_pos (1/8) last.1 last.2.1 last.2.2 i)).ne'
  rw [mul_comm, mul_div_cancel_right₀ _ hi]

private theorem fullTransition_mul {d : ℕ} (last : BiasInnovationSeed)
    (c : ℝ) (f : BiasInnovationSeed → SignState (d+1) → ℝ) :
    fullBiasTransitionMean last (fun s ξ => c * f s ξ) = c * fullBiasTransitionMean last f := by
  simp only [fullBiasTransitionMean, reset_mul, pairStepMean_mul]

/-- The normalized full draw has centered unit marginal shocks and exactly
the DCC conditional second moments on all pairs, including cross blocks. -/
theorem fullBiasShockDraw_moments {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ) :
    (∀ i, fullBiasTransitionMean last (fun s ξ => fullBiasShockDraw last v s ξ i) = 0) ∧
    (∀ i j, fullBiasTransitionMean last (fun s ξ =>
      fullBiasShockDraw last v s ξ i * fullBiasShockDraw last v s ξ j) =
      fullBiasRawState last v i j /
        (Real.sqrt (fullBiasRawState last v i i) * Real.sqrt (fullBiasRawState last v j j))) := by
  constructor
  · intro i
    simp_rw [fullBiasShockDraw, div_eq_mul_inv, mul_comm (fullBiasRawDraw last v _ _ _),
      fullTransition_mul, fullBiasRawDraw_mean, mul_zero]
  · intro i j
    simp_rw [fullBiasShockDraw, show ∀ x y a b : ℝ, (x/a)*(y/b) = (a*b)⁻¹*(x*y) from
      fun x y a b => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
      fullTransition_mul, fullBiasRawDraw_second, div_eq_mul_inv]
    ring

theorem fullBiasShockDraw_unitSecond {d : ℕ} (last : BiasInnovationSeed) (v : Fin d → ℝ)
    (i : Fin 2 ⊕ Fin d) :
    fullBiasTransitionMean last (fun s ξ => (fullBiasShockDraw last v s ξ i)^2) = 1 := by
  have hi : 0 < fullBiasRawState last v i i := (fullBiasRawState_posDef last v).diag_pos
  simp_rw [pow_two]
  rw [(fullBiasShockDraw_moments last v).2 i i, Real.mul_self_sqrt hi.le, div_self hi.ne']

/-- A state stores the previous pair seed and the previous auxiliary shock.
Advancing with a weighted pair seed and fresh auxiliary signs gives the
exact finite-horizon transition for any number of coordinates. -/
def fullBiasAdvance {d : ℕ} (state : BiasInnovationSeed × (Fin d → ℝ))
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) : BiasInnovationSeed × (Fin d → ℝ) :=
  (s, fun i => fullBiasShockDraw state.1 state.2 s ξ (Sum.inr i))

theorem fullBiasAdvance_shock {d : ℕ} (state : BiasInnovationSeed × (Fin d → ℝ))
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) :
    Sum.elim (pairShock (fullBiasAdvance state s ξ).1) (fullBiasAdvance state s ξ).2 =
      fullBiasShockDraw state.1 state.2 s ξ := by
  funext i
  cases i with
  | inl i => exact (fullBiasShockDraw_preserves_pair state.1 state.2 s ξ i).symm
  | inr i => rfl

private def auxDenominator (x : ℝ) : ℝ := Real.sqrt (baseWeight + shockWeight*x^2)

private theorem auxDenominator_pos (x : ℝ) : 0 < auxDenominator x := by
  apply Real.sqrt_pos.2
  have hx := sq_nonneg x
  positivity

private theorem auxDenominator_sqrt_le (x : ℝ) : Real.sqrt baseWeight ≤ auxDenominator x := by
  unfold auxDenominator
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem normalizedAffineDistance_le (x y : ℝ) :
    shockWeight*(x/auxDenominator x-y/auxDenominator y)^2 +
      baseWeight*((auxDenominator x)⁻¹-(auxDenominator y)⁻¹)^2 ≤
        (shockWeight/baseWeight)*(x-y)^2 := by
  let u := auxDenominator x
  let v := auxDenominator y
  let q := shockWeight*(x/u-y/v)^2 + baseWeight*(u⁻¹-v⁻¹)^2
  have hu := auxDenominator_pos x
  have hv := auxDenominator_pos y
  have hU : u^2 = baseWeight + shockWeight*x^2 :=
    Real.sq_sqrt (by have := sq_nonneg x; positivity)
  have hV : v^2 = baseWeight + shockWeight*y^2 :=
    Real.sq_sqrt (by have := sq_nonneg y; positivity)
  have hProd : baseWeight ≤ u*v := by
    calc
      _ = Real.sqrt baseWeight * Real.sqrt baseWeight :=
        (Real.mul_self_sqrt (show 0 ≤ baseWeight by norm_num)).symm
      _ ≤ _ := mul_le_mul (auxDenominator_sqrt_le x) (auxDenominator_sqrt_le y)
        (Real.sqrt_nonneg _) hu.le
  have hq : 0 ≤ q := by
    unfold q
    positivity
  have hid : (u*v)*q = shockWeight*(x-y)^2-(u-v)^2 := by
    calc
      _ = (baseWeight + shockWeight*x^2)*(v/u) +
          (baseWeight + shockWeight*y^2)*(u/v) -
            2*(baseWeight + shockWeight*x*y) := by
        unfold q
        field_simp [show u ≠ 0 from hu.ne', show v ≠ 0 from hv.ne']
        ring
      _ = 2*u*v - 2*(baseWeight + shockWeight*x*y) := by
        rw [← hU, ← hV]
        field_simp [show u ≠ 0 from hu.ne', show v ≠ 0 from hv.ne']
        ring
      _ = _ := by linear_combination hU + hV
  have hBound : baseWeight*q ≤ shockWeight*(x-y)^2 :=
    (mul_le_mul_of_nonneg_right hProd hq).trans (hid.le.trans (sub_le_self _ (sq_nonneg _)))
  change q ≤ (shockWeight/baseWeight)*(x-y)^2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by norm_num : 0 < baseWeight)).mpr (by simpa only [mul_comm] using hBound)

private def twoSignCoefficients {d : ℕ} (i : Fin d) (a b : ℝ) : Fin (d+1) → ℝ :=
  Fin.cases a (fun j => if j = i then b else 0)

private theorem signLinear_twoSignCoefficients {d : ℕ} (i : Fin d) (a b : ℝ) (ξ : SignState (d+1)) :
    signLinear (twoSignCoefficients i a b) ξ = a*signVector ξ 0 + b*signVector ξ i.succ := by
  simp [signLinear, Fin.sum_univ_succ, twoSignCoefficients, ite_mul]

private theorem twoSignCoefficients_sq {d : ℕ} (i : Fin d) (a b : ℝ) :
    twoSignCoefficients i a b ⬝ᵥ twoSignCoefficients i a b = a^2+b^2 := by
  simp [dotProduct, Fin.sum_univ_succ, twoSignCoefficients, ite_mul, mul_ite, pow_two]

private theorem fullBiasShockDraw_extra_formula {d : ℕ} (last : BiasInnovationSeed)
    (v : Fin d → ℝ) (s : BiasInnovationSeed) (ξ : SignState (d+1)) (i : Fin d) :
    fullBiasShockDraw last v s ξ (Sum.inr i) =
      (v i/auxDenominator (v i))*(fittedCommon last s + Real.sqrt (commonRemainder last)*signVector ξ 0) +
        (auxDenominator (v i))⁻¹*Real.sqrt baseWeight*signVector ξ i.succ := by
  unfold fullBiasShockDraw
  rw [fullBiasRawState_extra, Matrix.one_apply_eq, mul_one, ← pow_two (v i)]
  change (v i*fittedCommon last s + signLinear
    (twoSignCoefficients i (v i*Real.sqrt (commonRemainder last)) (Real.sqrt baseWeight)) ξ) /
      auxDenominator (v i) = _
  rw [signLinear_twoSignCoefficients]
  simp only [div_eq_mul_inv]
  ring

/-- A fixed choice of coordinate signs acts on the auxiliary shocks. -/
def fullBiasReflectAux {d : ℕ} (σ : SignState d) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i => signVector σ i * v i

private def reflectAuxFresh {d : ℕ} (σ : SignState d) (ξ : SignState (d+1)) : SignState (d+1) :=
  Fin.cases (ξ 0) (fun i => if σ i then ξ i.succ else !ξ i.succ)

private theorem reflectAuxFresh_twice {d : ℕ} (σ : SignState d) (ξ : SignState (d+1)) :
    reflectAuxFresh σ (reflectAuxFresh σ ξ) = ξ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · cases h : σ j <;> simp [reflectAuxFresh, h]

/-- Reflect the idiosyncratic innovations while keeping the common innovation fixed. -/
def fullBiasReflectFresh {d : ℕ} (σ : SignState d) : Equiv.Perm (SignState (d+1)) where
  toFun := reflectAuxFresh σ
  invFun := reflectAuxFresh σ
  left_inv := reflectAuxFresh_twice σ
  right_inv := reflectAuxFresh_twice σ

private theorem fullBiasReflectFresh_common {d : ℕ} (σ : SignState d) (ξ : SignState (d+1)) :
    signVector (fullBiasReflectFresh σ ξ) 0 = signVector ξ 0 := rfl

private theorem fullBiasReflectFresh_aux {d : ℕ} (σ : SignState d) (ξ : SignState (d+1)) (i : Fin d) :
    signVector (fullBiasReflectFresh σ ξ) i.succ = signVector σ i * signVector ξ i.succ := by
  cases hσ : σ i <;> cases hξ : ξ i.succ <;>
    norm_num [fullBiasReflectFresh, reflectAuxFresh, signVector, hσ, hξ]

theorem fullBiasTransitionMean_reflectFresh {d : ℕ} (last : BiasInnovationSeed) (σ : SignState d)
    (g : BiasInnovationSeed → SignState (d+1) → ℝ) :
    fullBiasTransitionMean last (fun s ξ => g s (fullBiasReflectFresh σ ξ)) =
      fullBiasTransitionMean last g := by
  unfold fullBiasTransitionMean
  apply congrArg (biasInnovationTransitionMean last.1)
  funext s
  unfold uniformReset
  rw [Equiv.sum_comp (fullBiasReflectFresh σ) (g s)]

/-- The original normalized recursion commutes with every choice
of reflected auxiliary coordinates and their fresh signs. -/
theorem fullBiasAdvance_reflect {d : ℕ} (last s : BiasInnovationSeed) (σ : SignState d)
    (v : Fin d → ℝ) (ξ : SignState (d+1)) :
    (fullBiasAdvance (last,fullBiasReflectAux σ v) s (fullBiasReflectFresh σ ξ)).2 =
      fullBiasReflectAux σ (fullBiasAdvance (last,v) s ξ).2 := by
  funext i
  have hden : auxDenominator (signVector σ i * v i) = auxDenominator (v i) := by
    simp [auxDenominator, mul_pow, signVector_sq]
  simp only [fullBiasAdvance, fullBiasShockDraw_extra_formula, hden,
    fullBiasReflectFresh_common, fullBiasReflectFresh_aux, fullBiasReflectAux]
  simp only [div_eq_mul_inv]
  ring

private theorem auxDenominator_continuous : Continuous auxDenominator := by
  unfold auxDenominator
  fun_prop

/-- With a fixed prior pair seed and innovation, the auxiliary transition
is continuous in the prior auxiliary shock. -/
theorem fullBiasAdvance_aux_continuous {d : ℕ} (last s : BiasInnovationSeed)
    (ξ : SignState (d+1)) :
    Continuous (fun v : Fin d → ℝ => (fullBiasAdvance (last,v) s ξ).2) := by
  apply continuous_pi fun i => ?_
  simp only [fullBiasAdvance, fullBiasShockDraw_extra_formula]
  have h : Continuous (fun v : Fin d → ℝ => auxDenominator (v i)) :=
    auxDenominator_continuous.comp (continuous_apply i)
  have hinv := h.inv₀ (fun v => (auxDenominator_pos (v i)).ne')
  have hdiv := (continuous_apply i).div h (fun v => (auxDenominator_pos (v i)).ne')
  exact (hdiv.mul continuous_const).add ((hinv.mul continuous_const).mul continuous_const)

private theorem shockWeight_sqrt_mul_abs_le (x : ℝ) :
    Real.sqrt shockWeight * |x| ≤ auxDenominator x := by
  rw [← Real.sqrt_sq_eq_abs x, ← Real.sqrt_mul (show 0 ≤ shockWeight by norm_num)]
  unfold auxDenominator
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by norm_num))

private theorem fullBiasAdvance_coordinate_bound {d : ℕ} (last s : BiasInnovationSeed)
    (v : Fin d → ℝ) (ξ : SignState (d+1)) (i : Fin d) :
    |(fullBiasAdvance (last,v) s ξ).2 i| ≤
      (|fittedCommon last s| + Real.sqrt (commonRemainder last)) / Real.sqrt shockWeight + 1 := by
  simp only [fullBiasAdvance, fullBiasShockDraw_extra_formula]
  have hpos := auxDenominator_pos (v i)
  have ha : |v i / auxDenominator (v i)| ≤ (Real.sqrt shockWeight)⁻¹ := by
    rw [abs_div, abs_of_pos hpos, inv_eq_one_div]
    apply (div_le_div_iff₀ hpos (Real.sqrt_pos.2 (by norm_num))).2
    simpa [mul_comm] using shockWeight_sqrt_mul_abs_le (v i)
  have hb : |fittedCommon last s + Real.sqrt (commonRemainder last) * signVector ξ 0| ≤
      |fittedCommon last s| + Real.sqrt (commonRemainder last) := by
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), signVector_abs, mul_one, le_refl]
  have hc : |(auxDenominator (v i))⁻¹ * Real.sqrt baseWeight * signVector ξ i.succ| ≤ 1 := by
    rw [abs_mul, signVector_abs, mul_one, ← div_eq_inv_mul,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hpos.le)]
    exact (div_le_one hpos).2 (auxDenominator_sqrt_le _)
  calc
    _ ≤ |v i / auxDenominator (v i)| *
          |fittedCommon last s + Real.sqrt (commonRemainder last) * signVector ξ 0| + 1 := by
      apply (abs_add_le ..).trans
      rw [abs_mul]
      exact add_le_add le_rfl hc
    _ ≤ (Real.sqrt shockWeight)⁻¹ * (|fittedCommon last s| + Real.sqrt (commonRemainder last)) + 1 :=
      add_le_add (mul_le_mul ha hb (abs_nonneg _) (by positivity)) le_rfl
    _ = _ := by rw [div_eq_inv_mul]

/-- A dimension-independent radius for the image of every possible update. -/
def fullBiasStateRadius : ℝ := 1 +
  ∑ p : BiasInnovationSeed × BiasInnovationSeed,
    (|fittedCommon p.1 p.2| + Real.sqrt (commonRemainder p.1)) / Real.sqrt shockWeight

theorem fullBiasStateRadius_nonneg : 0 ≤ fullBiasStateRadius := by
  unfold fullBiasStateRadius
  positivity

private theorem pair_bound_le_stateRadius (last s : BiasInnovationSeed) :
    (|fittedCommon last s| + Real.sqrt (commonRemainder last)) / Real.sqrt shockWeight + 1 ≤
      fullBiasStateRadius := by
  let f (p : BiasInnovationSeed × BiasInnovationSeed) :=
    (|fittedCommon p.1 p.2| + Real.sqrt (commonRemainder p.1)) / Real.sqrt shockWeight
  have hnonneg (p : BiasInnovationSeed × BiasInnovationSeed) : 0 ≤ f p :=
    div_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hsum : f (last, s) ≤ ∑ p : BiasInnovationSeed × BiasInnovationSeed, f p :=
    Finset.single_le_sum (fun p _ => hnonneg p) (Finset.mem_univ (last, s))
  change f (last,s) + 1 ≤ 1 + ∑ p : BiasInnovationSeed × BiasInnovationSeed, f p
  rw [add_comm (f (last,s))]
  exact add_le_add le_rfl hsum

theorem fullBiasAdvance_bounded {d : ℕ} (state : BiasInnovationSeed × (Fin d → ℝ))
    (s : BiasInnovationSeed) (ξ : SignState (d+1)) (i : Fin d) :
    |(fullBiasAdvance state s ξ).2 i| ≤ fullBiasStateRadius := by
  obtain ⟨last, v⟩ := state
  exact (fullBiasAdvance_coordinate_bound last s v ξ i).trans (pair_bound_le_stateRadius last s)

theorem fullBiasAdvance_coordinate_congr {d : ℕ} (last s : BiasInnovationSeed)
    {v w : Fin d → ℝ} (ξ : SignState (d+1)) {i : Fin d} (h : v i = w i) :
    (fullBiasAdvance (last,v) s ξ).2 i = (fullBiasAdvance (last,w) s ξ).2 i := by
  simp only [fullBiasAdvance, fullBiasShockDraw_extra_formula, h]

/-- Coupling two auxiliary states with the same new seed gives the
dimension-free squared-distance contraction `7/17` in each coordinate. -/
theorem fullBiasAdvance_coordinate_contraction {d : ℕ} (last : BiasInnovationSeed)
    (v w : Fin d → ℝ) (i : Fin d) :
    fullBiasTransitionMean last (fun s ξ =>
      ((fullBiasAdvance (last,v) s ξ).2 i - (fullBiasAdvance (last,w) s ξ).2 i)^2) ≤
      (7/17 : ℝ)*(v i-w i)^2 := by
  let p := v i/auxDenominator (v i) - w i/auxDenominator (w i)
  let q := (auxDenominator (v i))⁻¹ - (auxDenominator (w i))⁻¹
  let coef := twoSignCoefficients i (p*Real.sqrt (commonRemainder last)) (q*Real.sqrt baseWeight)
  have hd (s : BiasInnovationSeed) (ξ : SignState (d+1)) :
      (fullBiasAdvance (last,v) s ξ).2 i - (fullBiasAdvance (last,w) s ξ).2 i =
        p*fittedCommon last s + signLinear coef ξ := by
    dsimp only [fullBiasAdvance]
    rw [fullBiasShockDraw_extra_formula, fullBiasShockDraw_extra_formula,
      show coef = twoSignCoefficients i (p*Real.sqrt (commonRemainder last))
        (q*Real.sqrt baseWeight) from rfl, signLinear_twoSignCoefficients]
    unfold p q
    ring
  simp_rw [hd, pow_two]
  unfold fullBiasTransitionMean
  simp only [reset_affine_second, twoSignCoefficients_sq, coef, mul_pow,
    Real.sq_sqrt (commonRemainder_nonneg last), Real.sq_sqrt (show 0 ≤ baseWeight by norm_num)]
  have hM : (fun s => (p*fittedCommon last s)*(p*fittedCommon last s) +
        (p^2*commonRemainder last + q^2*baseWeight)) =
      (fun s => p^2*(fittedCommon last s)^2 + (p^2*commonRemainder last + q^2*baseWeight)) := by
    funext s
    ring
  rw [hM, pairStepMean_add, pairStepMean_mul]
  let c := p^2*commonRemainder last + q^2*baseWeight
  have hc : biasInnovationTransitionMean last.1 (fun _ => c) = c := by
    simpa only [mul_one, biasInnovationTransitionMean_one] using (pairStepMean_mul last.1 c (fun _ => 1))
  change p^2*biasInnovationTransitionMean last.1 (fun s => (fittedCommon last s)^2) +
    biasInnovationTransitionMean last.1 (fun _ => c) ≤ _
  rw [hc]
  have hFire : p^2*biasInnovationTransitionMean last.1 (fun s => (fittedCommon last s)^2) + c =
      shockWeight*p^2+baseWeight*q^2 := by
    unfold c
    linear_combination p^2 * fittedCommon_second_add_remainder last
  rw [hFire]
  have hRatio : shockWeight/baseWeight = (7/17 : ℝ) := by norm_num [shockWeight, baseWeight]
  simpa only [← pow_two, hRatio] using normalizedAffineDistance_le (v i) (w i)

theorem fullBiasTransitionMean_mono {d : ℕ} (last : BiasInnovationSeed)
    {f g : BiasInnovationSeed → SignState (d+1) → ℝ} (h : ∀ s ξ, f s ξ ≤ g s ξ) :
    fullBiasTransitionMean last f ≤ fullBiasTransitionMean last g := by
  unfold fullBiasTransitionMean biasInnovationTransitionMean uniformReset
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Finset.sum_le_sum fun ξ _ => h s ξ)
      (Nat.cast_nonneg _)) (biasInnovationTransitionWeight_nonneg last.1 s)

/-- Lower bound on the magnitude of the idiosyncratic sign coefficient
when the preceding auxiliary coordinate is at most R in magnitude. -/
def fullBiasAuxShockFloor (R : ℝ) : ℝ :=
  Real.sqrt (17/24) / Real.sqrt (17/24+(7/24)*R^2)

theorem fullBiasAuxShockFloor_pos (R : ℝ) : 0 < fullBiasAuxShockFloor R := by
  unfold fullBiasAuxShockFloor
  positivity

private theorem fullBiasAuxShockFloor_le_coefficient {R x : ℝ} (h : |x| ≤ R) :
    fullBiasAuxShockFloor R ≤ Real.sqrt baseWeight / auxDenominator x := by
  have hSq := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at hSq
  unfold fullBiasAuxShockFloor
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (auxDenominator_pos x)
  unfold auxDenominator
  exact Real.sqrt_le_sqrt (by linarith only [hSq])

private theorem fullBiasAuxShockFloor_uniformReset {d : ℕ} (last s : BiasInnovationSeed)
    (v : Fin d → ℝ) (i : Fin d) {R : ℝ} (hR : |v i| ≤ R) :
    (1/2 : ℝ) ≤ uniformReset (fun ξ => if
      fullBiasAuxShockFloor R ≤ |fullBiasShockDraw last v s ξ (Sum.inr i)| then 1 else 0) := by
  let e := fullBiasReflectFresh (fun j : Fin d => decide (j ≠ i))
  let c := fullBiasAuxShockFloor R
  let G (ξ : SignState (d+1)) : ℝ :=
    if c ≤ |fullBiasShockDraw last v s ξ (Sum.inr i)| then 1 else 0
  let A := (auxDenominator (v i))⁻¹ * Real.sqrt baseWeight
  have hA : c ≤ A := by
    simpa only [A, c, div_eq_mul_inv, mul_comm] using fullBiasAuxShockFloor_le_coefficient hR
  have hApos : 0 < A := (fullBiasAuxShockFloor_pos R).trans_le hA
  have hEach (ξ : SignState (d+1)) : (1 : ℝ) ≤ G ξ + G (e ξ) := by
    have hSign : signVector (e ξ) i.succ = - signVector ξ i.succ := by
      dsimp only [e]
      rw [fullBiasReflectFresh_aux]
      cases h : ξ i.succ <;> norm_num [signVector, h]
    have hCommon : signVector (e ξ) 0 = signVector ξ 0 := fullBiasReflectFresh_common _ _
    have hGood : c ≤ |fullBiasShockDraw last v s ξ (Sum.inr i)| ∨
        c ≤ |fullBiasShockDraw last v s (e ξ) (Sum.inr i)| := by
      by_contra! he
      rcases he with ⟨h₁,h₂⟩
      rw [fullBiasShockDraw_extra_formula] at h₁ h₂
      rw [hCommon,hSign] at h₂
      let f := (v i/auxDenominator (v i))*(fittedCommon last s +
        Real.sqrt (commonRemainder last)*signVector ξ 0)
      let u := signVector ξ i.succ
      change |f+A*u| < c at h₁
      change |f+A*(-u)| < c at h₂
      have hTri : |(f+A*u)-(f+A*(-u))| ≤ |f+A*u| + |f+A*(-u)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f+A*u) (-(f+A*(-u)))
      have hsgn : |u| = 1 := signVector_abs _ _
      rw [show (f+A*u)-(f+A*(-u)) = 2*A*u by ring,
        abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2*A), hsgn, mul_one] at hTri
      linarith
    rcases hGood with h | h
    · by_cases h' : c ≤ |fullBiasShockDraw last v s (e ξ) (Sum.inr i)| <;> norm_num [G,h,h']
    · by_cases h' : c ≤ |fullBiasShockDraw last v s ξ (Sum.inr i)| <;> norm_num [G,h,h']
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun ξ _ => hEach ξ)
  rw [Finset.sum_add_distrib, Equiv.sum_comp e G] at hSum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hSum
  change (1/2 : ℝ) ≤ uniformReset G
  unfold uniformReset
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := SignState (d+1)))).2
  linarith

/-- The positive pair packet and a nonvanishing shock on any specified
auxiliary coordinate occur jointly with probability at least 1/16,
uniformly in the dimension and the preceding bounded state. -/
theorem fullBiasTransition_terminal_configuration {d : ℕ} (last : BiasInnovationSeed)
    (v : Fin d → ℝ) (i : Fin d) {R : ℝ} (hR : |v i| ≤ R) :
    (1/16 : ℝ) ≤ fullBiasTransitionMean last (fun s ξ =>
      if s = (true,true,false) ∧
        fullBiasAuxShockFloor R ≤ |fullBiasShockDraw last v s ξ (Sum.inr i)| then 1 else 0) := by
  let s₀ : BiasInnovationSeed := (true,true,false)
  let H (s : BiasInnovationSeed) (ξ : SignState (d+1)) : ℝ :=
    if s = s₀ ∧ fullBiasAuxShockFloor R ≤ |fullBiasShockDraw last v s ξ (Sum.inr i)| then 1 else 0
  have hH : (1/2 : ℝ) ≤ uniformReset (H s₀) := by
    simpa only [H, eq_self, true_and] using fullBiasAuxShockFloor_uniformReset last s₀ v i hR
  have hWeight : (1/8 : ℝ) ≤ biasInnovationTransitionWeight last.1 s₀ := by
    cases hl : last.1 <;> norm_num [s₀,biasInnovationTransitionWeight,biasSign,hl]
  change (1/16 : ℝ) ≤ ∑ s, biasInnovationTransitionWeight last.1 s * uniformReset (H s)
  calc
    _ = (1/8 : ℝ)*(1/2) := by norm_num
    _ ≤ biasInnovationTransitionWeight last.1 s₀ * uniformReset (H s₀) :=
      mul_le_mul hWeight hH (by norm_num) (biasInnovationTransitionWeight_nonneg _ _)
    _ ≤ _ := by
      refine Finset.single_le_sum
        (f := fun s : BiasInnovationSeed => biasInnovationTransitionWeight last.1 s * uniformReset (H s))
        ?_ (Finset.mem_univ s₀)
      intro s _
      refine mul_nonneg (biasInnovationTransitionWeight_nonneg last.1 s) ?_
      unfold uniformReset
      exact div_nonneg (Finset.sum_nonneg fun ξ _ => by unfold H; split <;> norm_num) (Nat.cast_nonneg _)

private def positiveRunSeed : BiasInnovationSeed := (true,true,false)

private def positiveRunCoefficient : ℝ :=
  fittedCommon positiveRunSeed positiveRunSeed - Real.sqrt (commonRemainder positiveRunSeed)

private theorem positiveRun_pairEnergy : pairEnergy positiveRunSeed = 3088/1575 := by
  norm_num [pairEnergy, pairPrecisionVector, dotProduct, Fin.sum_univ_two,
    pairShock, positiveRunSeed, biasInnovation, biasAmplitude, biasSign]

private theorem positiveRun_fittedCommon :
    fittedCommon positiveRunSeed positiveRunSeed =
      (8/6913)*Real.sqrt (18/25) + (3080/6913)*Real.sqrt (32/25) := by
  unfold fittedCommon pairRegression
  rw [positiveRun_pairEnergy]
  norm_num [dotProduct, Fin.sum_univ_two, pairPrecisionVector, pairRawDraw, pairScale,
    pairRaw, biasDccRaw, biasDccTarget, pairShock, positiveRunSeed, biasInnovation,
    biasAmplitude, biasSign, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, baseWeight, shockWeight]
  ring

private theorem positiveRunCoefficient_abs_le : |positiveRunCoefficient| ≤ (1/2 : ℝ) := by
  have h₀ : Real.sqrt (18/25 : ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (18/25 : ℝ) ≤ 1)
  have h₁ : Real.sqrt (32/25 : ℝ) ≤ 6/5 := by
    refine (Real.sqrt_le_sqrt (by norm_num : (32/25 : ℝ) ≤ (6/5 : ℝ)^2)).trans_eq ?_
    exact Real.sqrt_sq (by norm_num)
  have hR : commonRemainder positiveRunSeed = 8925/55304 := by
    unfold commonRemainder
    rw [positiveRun_pairEnergy]
    norm_num [baseWeight,shockWeight]
  have hL : (1/3 : ℝ) ≤ Real.sqrt (8925/55304) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hU : Real.sqrt (8925/55304 : ℝ) ≤ 1/2 := by
    refine (Real.sqrt_le_sqrt (by norm_num : (8925/55304 : ℝ) ≤ (1/2 : ℝ)^2)).trans_eq ?_
    exact Real.sqrt_sq (by norm_num)
  rw [positiveRunCoefficient, positiveRun_fittedCommon, hR, abs_le]
  constructor <;>
    linarith only [h₀,h₁,hL,hU,Real.sqrt_nonneg (18/25 : ℝ),Real.sqrt_nonneg (32/25 : ℝ)]

/-- The deterministic auxiliary-coordinate update when the protected
packet repeats and the common and individual fresh signs are fixed. -/
def fullBiasAuxPositiveRunMap (x : ℝ) : ℝ :=
  (x/auxDenominator x)*positiveRunCoefficient + (auxDenominator x)⁻¹*Real.sqrt baseWeight

theorem fullBiasAdvance_aux_positiveRun {d : ℕ}
    (v : Fin d → ℝ) (ξ : SignState (d+1)) (i : Fin d) (h₀ : ξ 0 = false) (h₁ : ξ i.succ = true) :
    (fullBiasAdvance ((true,true,false),v) (true,true,false) ξ).2 i =
      fullBiasAuxPositiveRunMap (v i) := by
  change fullBiasShockDraw positiveRunSeed v positiveRunSeed ξ (Sum.inr i) = _
  rw [fullBiasShockDraw_extra_formula]
  simp [signVector,h₀,h₁,fullBiasAuxPositiveRunMap,positiveRunCoefficient,sub_eq_add_neg]

theorem fullBiasAuxPositiveRunMap_contracting :
    ContractingWith (15/16 : NNReal) fullBiasAuxPositiveRunMap := by
  refine ⟨by norm_num, (lipschitzWith_iff_dist_le_mul).2 ?_⟩
  intro x y
  change dist (fullBiasAuxPositiveRunMap x) (fullBiasAuxPositiveRunMap y) ≤
    ((15/16 : NNReal) : ℝ) * dist x y
  rw [Real.dist_eq, Real.dist_eq]
  have hC : positiveRunCoefficient^2 ≤ shockWeight := by
    have h := pow_le_pow_left₀ (abs_nonneg _) positiveRunCoefficient_abs_le 2
    rw [sq_abs] at h
    norm_num [shockWeight] at h ⊢
    linarith
  let u := x/auxDenominator x-y/auxDenominator y
  let v := (auxDenominator x)⁻¹-(auxDenominator y)⁻¹
  let C := positiveRunCoefficient
  let D := Real.sqrt baseWeight
  have hSq : (fullBiasAuxPositiveRunMap x-fullBiasAuxPositiveRunMap y)^2 = (C*u+D*v)^2 := by
    unfold fullBiasAuxPositiveRunMap C D u v
    ring
  have hYoung : (C*u+D*v)^2 ≤ 2*(shockWeight*u^2+baseWeight*v^2) := by
    have hCu : C^2*u^2 ≤ shockWeight*u^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    have hd : D^2 = baseWeight := Real.sq_sqrt (by norm_num [baseWeight])
    have hD : (D*v)^2 = baseWeight*v^2 := by rw [mul_pow,hd]
    nlinarith only [hCu, hD, sq_nonneg (C*u-D*v),
      show (C*u)^2 = C^2*u^2 by ring]
  have hNorm := normalizedAffineDistance_le x y
  change shockWeight*u^2+baseWeight*v^2 ≤ (shockWeight/baseWeight)*(x-y)^2 at hNorm
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))).mp
  rw [sq_abs, mul_pow, sq_abs, hSq]
  refine hYoung.trans ((mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans ?_)
  norm_num [baseWeight,shockWeight]
  nlinarith only [sq_nonneg (x-y)]

theorem fullBiasAuxPositiveRunMap_zero : fullBiasAuxPositiveRunMap 0 = 1 := by
  unfold fullBiasAuxPositiveRunMap auxDenominator
  simp

/-- A repeated positive packet makes the third shock converge uniformly
from all bounded preceding states to the same strictly positive value. -/
theorem fullBiasAuxPositiveRun_fixedPoint :
    ∃ xStar : ℝ, (16/31 : ℝ) ≤ xStar ∧ xStar ≤ fullBiasStateRadius ∧
      fullBiasAuxPositiveRunMap xStar = xStar ∧
      ∀ (n : ℕ) (x : ℝ), |x| ≤ fullBiasStateRadius →
        |(fullBiasAuxPositiveRunMap^[n]) x - xStar| ≤
          (15/16 : ℝ)^n * (2*fullBiasStateRadius) := by
  let f := fullBiasAuxPositiveRunMap
  have hC : ContractingWith (15/16 : NNReal) f := fullBiasAuxPositiveRunMap_contracting
  let xStar := hC.fixedPoint f
  have hFix : f xStar = xStar := hC.fixedPoint_isFixedPt
  have hL (x y : ℝ) : |f x-f y| ≤ (15/16 : ℝ)*|x-y| := by
    simpa [Real.dist_eq] using hC.dist_le_mul x y
  have hAtZero := hL xStar 0
  change |f xStar-fullBiasAuxPositiveRunMap 0| ≤ _ at hAtZero
  rw [hFix, fullBiasAuxPositiveRunMap_zero,sub_zero] at hAtZero
  have hPos : 0 < xStar := by
    by_contra! he
    rw [abs_of_nonpos he, abs_of_nonpos (by linarith : xStar-1 ≤ 0)] at hAtZero
    linarith
  rw [abs_of_pos hPos] at hAtZero
  have hLower : (16/31 : ℝ) ≤ xStar := by linarith only [neg_abs_le (xStar-1),hAtZero]
  have hBound : |xStar| ≤ fullBiasStateRadius := by
    let ξ : SignState 2 := fun j => decide (j ≠ 0)
    have h := fullBiasAdvance_bounded ((true,true,false), (fun _ : Fin 1 => xStar))
      (true,true,false) ξ 0
    rw [fullBiasAdvance_aux_positiveRun _ _ _ (by simp [ξ]) (by decide)] at h
    change |f xStar| ≤ _ at h
    rwa [hFix] at h
  refine ⟨xStar,hLower,by simpa only [abs_of_pos hPos] using hBound,hFix,?_⟩
  intro n x hx
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero,one_mul]
    have h : |x-xStar| ≤ |x|+|xStar| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-xStar)
    exact h.trans ((add_le_add hx hBound).trans_eq (by ring))
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← hFix]
    refine (hL _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring)

theorem fullBiasPositiveRun_seed_weight (h : Bool) :
    (1/8 : ℝ) ≤ biasInnovationTransitionWeight h (true,true,false) := by
  cases h <;> norm_num [biasInnovationTransitionWeight,biasSign]

private theorem positiveRun_sign_weight {d : ℕ} (i : Fin d) :
    uniformReset (fun ξ : SignState (d+1) => if ξ 0 = false ∧ ξ i.succ = true then 1 else 0) =
      (1/4 : ℝ) := by
  have h : (fun ξ : SignState (d+1) => if ξ 0 = false ∧ ξ i.succ = true then (1 : ℝ) else 0) =
      fun ξ => (1/4)*(1+signVector ξ i.succ+(-1)*signVector ξ 0+
        (-1)*(signVector ξ 0*signVector ξ i.succ)) := by
    funext ξ
    cases h₀ : ξ 0 <;> cases h₁ : ξ i.succ <;> norm_num [signVector,h₀,h₁]
  rw [h]
  have hn : (0 : Fin (d+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [reset_mul, reset_add, uniformReset_one, uniformReset_mean, uniformReset_second,
    Matrix.one_apply_ne hn]
  norm_num

/-- Each step of the prescribed run has probability at least 1/32
conditional on the full preceding state and uniformly in dimension. -/
theorem fullBiasTransition_positiveRun_weight {d : ℕ} (last : BiasInnovationSeed) (i : Fin d) :
    (1/32 : ℝ) ≤ fullBiasTransitionMean last (fun s (ξ : SignState (d+1)) =>
      if s = (true,true,false) ∧ ξ 0 = false ∧ ξ i.succ = true then 1 else 0) := by
  let s₀ := positiveRunSeed
  have hG (s : BiasInnovationSeed) :
      uniformReset (fun ξ : SignState (d+1) => if
        s = s₀ ∧ ξ 0 = false ∧ ξ i.succ = true then (1 : ℝ) else 0) =
        if s = s₀ then 1/4 else 0 := by
    by_cases hs : s = s₀
    · simpa only [hs,true_and,ite_true] using positiveRun_sign_weight i
    · simp [hs,uniformReset]
  change (1/32 : ℝ) ≤ biasInnovationTransitionMean last.1 (fun s =>
    uniformReset (fun ξ : SignState (d+1) => if s = s₀ ∧ ξ 0 = false ∧ ξ i.succ = true then 1 else 0))
  simp_rw [hG,biasInnovationTransitionMean,mul_ite,mul_zero]
  simp
  have h : (1/32 : ℝ) ≤ biasInnovationTransitionWeight last.1 (true,true,false)*(1/4) := by
    linarith only [fullBiasPositiveRun_seed_weight last.1]
  simpa only [one_div,s₀,positiveRunSeed] using h

private theorem commonRemainder_floor (last : BiasInnovationSeed) :
    (1/10 : ℝ) ≤ commonRemainder last := by
  rcases last with ⟨h,u,s⟩
  cases h <;> cases u <;> cases s <;>
    norm_num [commonRemainder,baseWeight,shockWeight,pairEnergy,pairPrecisionVector,
      dotProduct,Fin.sum_univ_two,pairShock,biasInnovation,biasAmplitude,biasSign]

private theorem uniformReset_affine_sign_sq {m : ℕ} (q : Fin m) (F C : ℝ) :
    uniformReset (fun ξ => (F+C*signVector ξ q)^2) = F^2+C^2 := by
  have h : (fun ξ : SignState m => (F+C*signVector ξ q)^2) =
      fun ξ => (F^2+2*F*C*signVector ξ q)+C^2 := by
    funext ξ
    linear_combination C^2 * signVector_sq ξ q
  rw [h]
  have hConst (c : ℝ) : uniformReset (N := m) (fun _ => c) = c := by
    simpa only [mul_one,uniformReset_one] using reset_mul (n := m) c (fun _ => 1)
  simp only [reset_add,reset_mul,uniformReset_mean,mul_zero,add_zero,hConst]

private theorem uniformReset_aux_square_variation {d : ℕ} (last s : BiasInnovationSeed)
    (v : Fin d → ℝ) (i : Fin d) :
    4*baseWeight*(v i)^2*commonRemainder last/(baseWeight+shockWeight*(v i)^2)^2 ≤
      uniformReset (fun ξ => (fullBiasShockDraw last v s ξ (Sum.inr i)^2-1)^2) := by
  let denom := auxDenominator (v i)
  let P := v i/denom
  let B := denom⁻¹*Real.sqrt baseWeight
  let F := fittedCommon last s
  let C := Real.sqrt (commonRemainder last)
  let A (ξ : SignState (d+1)) := P*(F+C*signVector ξ 0)
  let G (ξ : SignState (d+1)) := (fullBiasShockDraw last v s ξ (Sum.inr i)^2-1)^2
  let e := fullBiasReflectFresh (fun j : Fin d => decide (j ≠ i))
  have hPair (ξ : SignState (d+1)) : 8*B^2*(A ξ)^2 ≤ G ξ+G (e ξ) := by
    have hSign : signVector (e ξ) i.succ = -signVector ξ i.succ := by
      dsimp only [e]
      rw [fullBiasReflectFresh_aux]
      cases h : ξ i.succ <;> norm_num [signVector,h]
    have hCommon : signVector (e ξ) 0 = signVector ξ 0 := fullBiasReflectFresh_common _ _
    have hG (η : SignState (d+1)) : G η = ((A η+B*signVector η i.succ)^2-1)^2 := by
      unfold G
      rw [fullBiasShockDraw_extra_formula]
    rw [hG,hG,hSign,show A (e ξ) = A ξ by unfold A; rw [hCommon]]
    cases h : ξ i.succ <;> norm_num [signVector,h] <;>
      nlinarith only [sq_nonneg ((A ξ)^2+B^2-1)]
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun ξ _ => hPair ξ)
  rw [Finset.sum_add_distrib,Equiv.sum_comp e G,← Finset.mul_sum] at hSum
  have hCard : 0 < (Fintype.card (SignState (d+1)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hAvg : 4*B^2*uniformReset (fun ξ => (A ξ)^2) ≤ uniformReset G := by
    unfold uniformReset
    apply (le_div_iff₀ hCard).2
    rw [← mul_div_assoc,div_mul_cancel₀ _ hCard.ne']
    linarith only [hSum]
  have hM : uniformReset (fun ξ => (A ξ)^2) = P^2*(F^2+C^2) := by
    simp only [A,mul_pow,reset_mul]
    rw [uniformReset_affine_sign_sq]
  rw [hM] at hAvg
  have hDen : denom ≠ 0 := (auxDenominator_pos (v i)).ne'
  have hDenSq : denom^2 = baseWeight+shockWeight*(v i)^2 :=
    Real.sq_sqrt (by have := sq_nonneg (v i); positivity)
  have hB : B^2 = baseWeight/denom^2 := by
    unfold B
    rw [mul_pow,Real.sq_sqrt (by norm_num [baseWeight]),inv_pow,div_eq_mul_inv,mul_comm]
  have hP : P^2 = (v i)^2/denom^2 := by unfold P; rw [div_pow]
  have hC : C^2 = commonRemainder last := Real.sq_sqrt (commonRemainder_nonneg last)
  calc
    _ = 4*B^2*(P^2*C^2) := by
      rw [hB,hP,hC,← hDenSq]
      field_simp
    _ ≤ 4*B^2*(P^2*(F^2+C^2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg F)) (sq_nonneg P)) (by positivity)
    _ ≤ _ := hAvg

def fullBiasAuxSquareVariationConstant (R : ℝ) : ℝ :=
  4*(17/24)*(1/10)/((17/24+(7/24)*R^2)^2)

theorem fullBiasAuxSquareVariationConstant_pos (R : ℝ) :
    0 < fullBiasAuxSquareVariationConstant R := by
  unfold fullBiasAuxSquareVariationConstant
  positivity

/-- The one-step variance of the squared auxiliary innovation is
bounded below by a positive constant times the preceding squared shock. -/
theorem fullBiasTransition_aux_square_variation {d : ℕ} (last : BiasInnovationSeed)
    (v : Fin d → ℝ) (i : Fin d) {R : ℝ} (hR : |v i| ≤ R) :
    fullBiasAuxSquareVariationConstant R*(v i)^2 ≤ fullBiasTransitionMean last
      (fun s ξ => (fullBiasShockDraw last v s ξ (Sum.inr i)^2-1)^2) := by
  have hSq : (v i)^2 ≤ R^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hR 2
    rw [sq_abs] at h
    exact h
  have hDen : (baseWeight+shockWeight*(v i)^2)^2 ≤ (baseWeight+shockWeight*R^2)^2 := by
    have h0 : 0 ≤ baseWeight+shockWeight*(v i)^2 :=
      add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hm := mul_le_mul_of_nonneg_left hSq (show 0 ≤ shockWeight by norm_num)
    exact pow_le_pow_left₀ h0 (by linarith only [hm]) 2
  have hPoint (s : BiasInnovationSeed) :
      fullBiasAuxSquareVariationConstant R*(v i)^2 ≤
        uniformReset (fun ξ => (fullBiasShockDraw last v s ξ (Sum.inr i)^2-1)^2) := by
    refine le_trans ?_ (uniformReset_aux_square_variation last s v i)
    unfold fullBiasAuxSquareVariationConstant
    calc
      _ = 4*baseWeight*(v i)^2*(1/10)/(baseWeight+shockWeight*R^2)^2 := by ring
      _ ≤ 4*baseWeight*(v i)^2*(1/10)/(baseWeight+shockWeight*(v i)^2)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by have := sq_nonneg (v i); positivity) hDen
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (commonRemainder_floor last) (by positivity)) (sq_nonneg _)
  change _ ≤ biasInnovationTransitionMean last.1 _
  have hConst (c : ℝ) : biasInnovationTransitionMean last.1 (fun _ => c) = c := by
    simpa only [mul_one,biasInnovationTransitionMean_one] using pairStepMean_mul last.1 c (fun _ => 1)
  calc
    _ = biasInnovationTransitionMean last.1 (fun _ => fullBiasAuxSquareVariationConstant R*(v i)^2) :=
      (hConst _).symm
    _ ≤ _ := by
      unfold biasInnovationTransitionMean
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hPoint s)
        (biasInnovationTransitionWeight_nonneg last.1 s)

/-- Two paths share each new pair seed and each new auxiliary sign. Their
auxiliary initial states may differ. -/
def fullBiasCoupledMean {d : ℕ} : ℕ → BiasInnovationSeed → (Fin d → ℝ) → (Fin d → ℝ) →
    (BiasInnovationSeed → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) → ℝ
  | 0, last, v, w, g => g last v w
  | n+1, last, v, w, g => fullBiasTransitionMean last (fun s ξ =>
      fullBiasCoupledMean n s (fullBiasAdvance (last,v) s ξ).2 (fullBiasAdvance (last,w) s ξ).2 g)

/-- The squared dependence on the auxiliary initialization decays
geometrically when both paths use the same innovations. -/
theorem fullBiasCoupledMean_coordinate_sq_le {d : ℕ} (n : ℕ) (last : BiasInnovationSeed)
    (v w : Fin d → ℝ) (i : Fin d) :
    fullBiasCoupledMean n last v w (fun _ x y => (x i-y i)^2) ≤
      (7/17 : ℝ)^n * (v i-w i)^2 := by
  induction n generalizing last v w with
  | zero => simp [fullBiasCoupledMean]
  | succ n ih =>
    let c := (7/17 : ℝ)^n
    rw [fullBiasCoupledMean]
    calc
      _ ≤ fullBiasTransitionMean last (fun s ξ => c *
          ((fullBiasAdvance (last,v) s ξ).2 i - (fullBiasAdvance (last,w) s ξ).2 i)^2) :=
        fullBiasTransitionMean_mono last (fun s ξ => ih s _ _)
      _ = c * fullBiasTransitionMean last (fun s ξ =>
          ((fullBiasAdvance (last,v) s ξ).2 i - (fullBiasAdvance (last,w) s ξ).2 i)^2) :=
        fullTransition_mul _ _ _
      _ ≤ c * ((7/17 : ℝ)*(v i-w i)^2) :=
        mul_le_mul_of_nonneg_left (fullBiasAdvance_coordinate_contraction last v w i)
          (by unfold c; positivity)
      _ = _ := by rw [pow_succ (7/17 : ℝ) n, mul_assoc]

/-- Moving a zero initialization one date further into the past changes
the forecasted shock by at most `(7/17)^n` in mean square, conditional on
any initial pair state. -/
theorem fullBiasCoupledMean_zeroStart_succ_sq_le {d : ℕ} (n : ℕ)
    (last : BiasInnovationSeed) (i : Fin d) :
    fullBiasTransitionMean last (fun s ξ =>
      fullBiasCoupledMean n s (0 : Fin d → ℝ) (fullBiasAdvance (last,0) s ξ).2
        (fun _ x y => (x i-y i)^2)) ≤ (7/17 : ℝ)^n := by
  let c := (7/17 : ℝ)^n
  calc
    _ ≤ fullBiasTransitionMean last (fun s ξ => c * ((fullBiasAdvance (last,0) s ξ).2 i)^2) := by
      apply fullBiasTransitionMean_mono last
      intro s ξ
      simpa only [Pi.zero_apply, zero_sub, neg_sq] using
        fullBiasCoupledMean_coordinate_sq_le n s (0 : Fin d → ℝ) (fullBiasAdvance (last,0) s ξ).2 i
    _ = c * fullBiasTransitionMean last (fun s ξ => ((fullBiasAdvance (last,0) s ξ).2 i)^2) :=
      fullTransition_mul _ _ _
    _ = _ := by
      change c * fullBiasTransitionMean last (fun s ξ =>
        (fullBiasShockDraw last (0 : Fin d → ℝ) s ξ (Sum.inr i))^2) = _
      rw [fullBiasShockDraw_unitSecond, mul_one]

end
end PoetFormal.DCC
