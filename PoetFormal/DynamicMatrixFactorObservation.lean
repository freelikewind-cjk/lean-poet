import PoetFormal.DynamicMatrixFactorGaussian
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! An observation model for the Gaussian witness, using the original
normalization of Yu et al. A separate product factor supplies the entire
sequence of idiosyncratic Gaussian noise matrices. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Matrix

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

private theorem finiteGaussianProduct_absolutelyContinuous (n : ℕ) (v : Fin n → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i => gaussianReal 0 (v i)) ≪ (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero =>
    rw [volume_pi]
    have he : (Measure.pi fun i => gaussianReal 0 (v i)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := by
      congr 1
      funext i
      exact Fin.elim0 i
    exact he.le.absolutelyContinuous
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let μ := Measure.pi fun i => gaussianReal 0 (v i)
    let ν := (volume : Measure (Fin (n+1) → ℝ))
    have hm := measurePreserving_piFinSuccAbove (fun i => gaussianReal 0 (v i)) 0
    have hvol := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hr := (gaussianReal_absolutelyContinuous 0 (hv 0)).prod
      (ih (fun i => v ((0 : Fin (n+1)).succAbove i)) (fun i => hv _))
    have hh : μ.map e ≪ ν.map e := by rw [hm.map_eq, hvol.map_eq]; exact hr
    have hback := e.symm.measurableEmbedding.absolutelyContinuous_map hh
    simpa only [Measure.map_map e.symm.measurable e.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id] using hback

def innovationVector (t : ℕ) (ω : GaussianSeedPath) : Fin 4 → ℝ :=
  fun i => ω (some t, i)

def innovationLaw : Measure (Fin 4 → ℝ) :=
  Measure.pi fun i => seedMarginal (some 0, i)

instance : IsProbabilityMeasure innovationLaw := by unfold innovationLaw; infer_instance

theorem innovationVector_measurable (t : ℕ) : Measurable (innovationVector t) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (some t, i)

theorem innovationVector_hasLaw (t : ℕ) : HasLaw (innovationVector t) innovationLaw gaussianSeedLaw := by
  refine ⟨(innovationVector_measurable t).aemeasurable, ?_⟩
  have hinj : Function.Injective (fun i : Fin 4 => ((some t, i) : GaussianSeedIndex)) :=
    fun _ _ h => congrArg Prod.snd h
  exact (Measure.map_infinitePi_infinitePi_of_inj hinj).trans
    (Measure.infinitePi_eq_pi (fun i : Fin 4 => seedMarginal (some t, i)))

theorem innovationVector_iIndep : iIndepFun innovationVector gaussianSeedLaw := by
  apply (iIndepFun_iff_hasLaw_Pi_infinitePi innovationVector_hasLaw
    (measurable_pi_iff.2 innovationVector_measurable).aemeasurable).2
  refine ⟨(measurable_pi_iff.2 innovationVector_measurable).aemeasurable, ?_⟩
  let flat : GaussianSeedPath → (ℕ × Fin 4 → ℝ) := fun ω p => ω (some p.1, p.2)
  let curry := MeasurableEquiv.curry ℕ (Fin 4) ℝ
  have hflat : gaussianSeedLaw.map flat = Measure.infinitePi (fun p : ℕ × Fin 4 => seedMarginal (some p.1, p.2)) :=
    Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h =>
      Prod.ext (Option.some.inj (congrArg (fun p : GaussianSeedIndex => p.1) h))
        (congrArg (fun p : GaussianSeedIndex => p.2) h))
  change gaussianSeedLaw.map (curry ∘ flat) = _
  rw [← Measure.map_map curry.measurable (by fun_prop : Measurable flat), hflat]
  dsimp only [curry]
  rw [Measure.infinitePi_map_curry (fun t i => seedMarginal (some t, i))]
  congr 1
  funext t
  exact Measure.infinitePi_eq_pi (fun i : Fin 4 => seedMarginal (some t, i))

theorem innovationLaw_absolutelyContinuous : innovationLaw ≪ (volume : Measure (Fin 4 → ℝ)) :=
  finiteGaussianProduct_absolutelyContinuous 4 (fun i => Real.toNNReal (seedVariance (some 0, i)))
    (fun i => ne_of_gt (Real.toNNReal_pos.2 (seedVariance_pos (some 0, i))))

abbrev NoiseCoordinates (d : ℕ) := Fin (d+2) × Fin (d+2) → ℝ
abbrev NoisePath (d : ℕ) := ℕ → NoiseCoordinates d
abbrev ObservationPath (d : ℕ) := GaussianSeedPath × NoisePath d

def noiseMatrixLaw (d : ℕ) : Measure (NoiseCoordinates d) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (noiseMatrixLaw d) := by unfold noiseMatrixLaw; infer_instance

def noisePathLaw (d : ℕ) : Measure (NoisePath d) :=
  Measure.infinitePi fun _ => noiseMatrixLaw d

instance (d : ℕ) : IsProbabilityMeasure (noisePathLaw d) := by unfold noisePathLaw; infer_instance

def observationLaw (d : ℕ) : Measure (ObservationPath d) := gaussianSeedLaw.prod (noisePathLaw d)

instance (d : ℕ) : IsProbabilityMeasure (observationLaw d) := by unfold observationLaw; infer_instance

theorem observationLaw_map_fst (d : ℕ) : (observationLaw d).map Prod.fst = gaussianSeedLaw := by
  rw [observationLaw, Measure.map_fst_prod, measure_univ, one_smul]

theorem observationLaw_map_snd (d : ℕ) : (observationLaw d).map Prod.snd = noisePathLaw d := by
  rw [observationLaw, Measure.map_snd_prod, measure_univ, one_smul]

theorem factorNoise_independent (d : ℕ) :
    IndepFun (fun ω : ObservationPath d => ω.1) (fun ω : ObservationPath d => ω.2) (observationLaw d) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

theorem observationNoise_hasLaw (d t : ℕ) : HasLaw (fun ω : ObservationPath d => ω.2 t)
    (noiseMatrixLaw d) (observationLaw d) := by
  have hm : Measurable (fun ω : ObservationPath d => ω.2 t) := (measurable_pi_apply t).comp measurable_snd
  refine ⟨hm.aemeasurable, ?_⟩
  change (observationLaw d).map ((fun x : NoisePath d => x t) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, observationLaw_map_snd]
  exact Measure.infinitePi_map_eval (fun _ : ℕ => noiseMatrixLaw d) t

theorem observationNoise_iIndep (d : ℕ) :
    iIndepFun (fun t (ω : ObservationPath d) => ω.2 t) (observationLaw d) := by
  have hm : Measurable (fun ω : ObservationPath d => fun t => ω.2 t) := measurable_snd
  apply (iIndepFun_iff_hasLaw_Pi_infinitePi (observationNoise_hasLaw d) hm.aemeasurable).2
  exact ⟨hm.aemeasurable, observationLaw_map_snd d⟩

theorem observationInnovation_hasLaw (d t : ℕ) :
    HasLaw (fun ω : ObservationPath d => innovationVector t ω.1) innovationLaw (observationLaw d) :=
  (innovationVector_hasLaw t).comp ⟨measurable_fst.aemeasurable, observationLaw_map_fst d⟩

theorem observationInnovation_iIndep (d : ℕ) :
    iIndepFun (fun t (ω : ObservationPath d) => innovationVector t ω.1) (observationLaw d) := by
  have hm := measurable_pi_iff.2 innovationVector_measurable
  have hjoint := innovationVector_iIndep.hasLaw_infinitePi innovationVector_hasLaw hm.aemeasurable
  have hfst : HasLaw (Prod.fst : ObservationPath d → GaussianSeedPath) gaussianSeedLaw (observationLaw d) :=
    ⟨measurable_fst.aemeasurable, observationLaw_map_fst d⟩
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi (observationInnovation_hasLaw d)
    (hm.comp measurable_fst).aemeasurable).2 (hjoint.comp hfst)

theorem observationInnovation_moments (d t : ℕ) (i j : Fin 4) :
    (∫ ω : ObservationPath d, innovationVector t ω.1 i ∂observationLaw d) = 0 ∧
      MemLp (fun ω : ObservationPath d => innovationVector t ω.1 i) 2 (observationLaw d) ∧
      (∫ ω : ObservationPath d, innovationVector t ω.1 i * innovationVector t ω.1 j ∂observationLaw d) =
        innovationSecondMoment i j := by
  have hf : HasLaw (Prod.fst : ObservationPath d → GaussianSeedPath) gaussianSeedLaw (observationLaw d) :=
    ⟨measurable_fst.aemeasurable, observationLaw_map_fst d⟩
  refine ⟨?_, hf.memLp_comp (seed_memLp_two (some t, i)), ?_⟩
  · exact (hf.integral_comp (measurable_pi_apply (some t, i)).aestronglyMeasurable).trans (seedMean _)
  · exact (hf.integral_comp ((measurable_pi_apply (some t, i)).mul
      (measurable_pi_apply (some t, j))).aestronglyMeasurable).trans (gaussianInnovation_second t i j)

def coordinateLoading (d : ℕ) : Matrix (Fin (d+2)) (Fin 2) ℝ :=
  Matrix.of fun r i => if r.val = i.val then 1 else 0

def loadingIndex (d : ℕ) (i : Fin 2) : Fin (d+2) := ⟨i.val, by omega⟩

theorem coordinateLoading_eq (d : ℕ) (r : Fin (d+2)) (i : Fin 2) :
    coordinateLoading d r i = if r = loadingIndex d i then 1 else 0 := by
  simp [coordinateLoading, loadingIndex, Fin.ext_iff]

theorem loadingIndex_injective (d : ℕ) : Function.Injective (loadingIndex d) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin (d+2) => i.val) h)

theorem coordinateLoading_orthonormal (d : ℕ) : (coordinateLoading d)ᵀ * coordinateLoading d = 1 := by
  classical
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, coordinateLoading_eq, (loadingIndex_injective d).eq_iff,
    eq_comm]

def observationNoise (d t : ℕ) (ω : ObservationPath d) : Matrix (Fin (d+2)) (Fin (d+2)) ℝ :=
  Matrix.of fun i j => ω.2 t (i,j)

def observedMatrix (d t : ℕ) (ω : ObservationPath d) : Matrix (Fin (d+2)) (Fin (d+2)) ℝ :=
  (((d+2 : ℕ) : ℝ) • (coordinateLoading d * factorMatrix (fun i => gaussianFactor t i ω.1) *
    (coordinateLoading d)ᵀ)) + observationNoise d t ω

/-- Projection with the true loadings gives the paper's state-space model,
with projected noise divided by the signal strength λ=d+2. -/
theorem trueLoadingProjection_eq (d t : ℕ) (ω : ObservationPath d) :
    (((d+2 : ℕ) : ℝ)⁻¹ • ((coordinateLoading d)ᵀ * observedMatrix d t ω * coordinateLoading d)) =
      factorMatrix (fun i => gaussianFactor t i ω.1) +
        ((d+2 : ℕ) : ℝ)⁻¹ • ((coordinateLoading d)ᵀ * observationNoise d t ω * coordinateLoading d) := by
  simp only [observedMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_smul]
  have h : (((d+2 : ℕ) : ℝ)⁻¹ * ((d+2 : ℕ) : ℝ)) = 1 := inv_mul_cancel₀ (by positivity)
  rw [h, one_smul]
  congr 1
  calc
    _ = ((coordinateLoading d)ᵀ * coordinateLoading d) * factorMatrix (fun i => gaussianFactor t i ω.1) *
        ((coordinateLoading d)ᵀ * coordinateLoading d) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [coordinateLoading_orthonormal, Matrix.one_mul, Matrix.mul_one]

theorem observationNoiseCoord_hasLaw (d t : ℕ) (p : Fin (d+2) × Fin (d+2)) :
    HasLaw (fun ω : ObservationPath d => ω.2 t p) (gaussianReal 0 1) (observationLaw d) := by
  have h : HasLaw (fun x : NoiseCoordinates d => x p) (gaussianReal 0 1) (noiseMatrixLaw d) := by
    refine ⟨(measurable_pi_apply p).aemeasurable, ?_⟩
    change (Measure.pi fun _ : Fin (d+2) × Fin (d+2) => gaussianReal 0 1).map (fun x => x p) = _
    rw [Measure.pi_map_eval]
    simp
  exact h.comp (observationNoise_hasLaw d t)

theorem observationNoiseCoord_iIndep (d t : ℕ) :
    iIndepFun (fun p (ω : ObservationPath d) => ω.2 t p) (observationLaw d) := by
  have hm : ∀ p : Fin (d+2) × Fin (d+2), Measurable (fun ω : ObservationPath d => ω.2 t p) :=
    fun p => (measurable_pi_apply p).comp ((measurable_pi_apply t).comp measurable_snd)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun p => (hm p).aemeasurable)).2
  have h p := (observationNoiseCoord_hasLaw d t p).map_eq
  simp_rw [h]
  exact (observationNoise_hasLaw d t).map_eq

theorem observationNoiseCoord_mean (d t : ℕ) (p : Fin (d+2) × Fin (d+2)) :
    (∫ ω : ObservationPath d, ω.2 t p ∂observationLaw d) = 0 := by
  rw [(observationNoiseCoord_hasLaw d t p).integral_eq, integral_id_gaussianReal]

theorem observationNoiseCoord_memLp_two (d t : ℕ) (p : Fin (d+2) × Fin (d+2)) :
    MemLp (fun ω : ObservationPath d => ω.2 t p) 2 (observationLaw d) :=
  (observationNoiseCoord_hasLaw d t p).memLp (memLp_id_gaussianReal' 2 (by norm_num))

theorem observationNoiseCoord_square (d t : ℕ) (p : Fin (d+2) × Fin (d+2)) :
    (∫ ω : ObservationPath d, (ω.2 t p)^2 ∂observationLaw d) = 1 := by
  have h := (observationNoiseCoord_hasLaw d t p).variance_eq
  rw [variance_eq_integral (observationNoiseCoord_hasLaw d t p).aemeasurable,
    observationNoiseCoord_mean, variance_id_gaussianReal] at h
  simpa using h

/-- The directional second-moment requirement of Assumption 1 holds with equality, σ=1. -/
theorem observationNoise_linear_second (d t : ℕ) (u : NoiseCoordinates d) :
    (∫ ω : ObservationPath d, (∑ p, u p * ω.2 t p)^2 ∂observationLaw d) = ∑ p, (u p)^2 := by
  let μ := observationLaw d
  let z := fun (p : Fin (d+2) × Fin (d+2)) (ω : ObservationPath d) => u p * ω.2 t p
  have hz p : MemLp (z p) 2 μ := (observationNoiseCoord_memLp_two d t p).const_mul _
  have hmeas p : Measurable (fun ω : ObservationPath d => ω.2 t p) :=
    (measurable_pi_apply p).comp ((measurable_pi_apply t).comp measurable_snd)
  have hi p q (hpq : p ≠ q) : IndepFun (z p) (z q) μ :=
    ((observationNoiseCoord_iIndep d t).indepFun hpq).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hm : (∫ ω, ∑ p, z p ω ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun p _ => (hz p).integrable (by norm_num))]
    simp [z, μ, integral_const_mul, observationNoiseCoord_mean]
  have hf : (fun ω => ∑ p, z p ω) = ∑ p, z p := by funext ω; rw [Finset.sum_apply]
  have hv : variance (∑ p, z p) μ = ∑ p, (u p)^2 := by
    rw [IndepFun.variance_sum (fun p _ => hz p) (fun p _ q _ h => hi p q h)]
    apply Finset.sum_congr rfl
    intro p _
    rw [show z p = (fun ω : ObservationPath d => u p * ω.2 t p) from rfl, variance_const_mul,
      (observationNoiseCoord_hasLaw d t p).variance_eq, variance_id_gaussianReal]
    norm_num
  rw [← hf, variance_eq_integral (X := fun ω => ∑ p, z p ω) (Finset.measurable_fun_sum _
    (fun p _ => measurable_const.mul (hmeas p))).aemeasurable, hm] at hv
  simpa [z, μ] using hv

theorem trueLoadingNoiseProjection_apply (d t : ℕ) (ω : ObservationPath d) (i j : Fin 2) :
    ((coordinateLoading d)ᵀ * observationNoise d t ω * coordinateLoading d) i j =
      ω.2 t (loadingIndex d i, loadingIndex d j) := by
  classical
  simp [Matrix.mul_apply, coordinateLoading_eq, observationNoise, ite_mul, mul_ite]

/-- The normalized projected noise has exact squared Frobenius loss 4/λ². -/
theorem trueLoadingProjection_noise_energy (d t : ℕ) :
    (∫ ω : ObservationPath d, ∑ i : Fin 2, ∑ j : Fin 2,
        ((((d+2 : ℕ) : ℝ)⁻¹ • ((coordinateLoading d)ᵀ * observationNoise d t ω * coordinateLoading d)) i j)^2
      ∂observationLaw d) = 4 / (((d+2 : ℕ) : ℝ)^2) := by
  let c := (((d+2 : ℕ) : ℝ)⁻¹)
  let μ := observationLaw d
  have hi (i j : Fin 2) : Integrable (fun ω : ObservationPath d =>
      c^2 * (ω.2 t (loadingIndex d i, loadingIndex d j))^2) μ := by
    have h := observationNoiseCoord_memLp_two d t (loadingIndex d i, loadingIndex d j)
    exact ((h.fun_mul h : MemLp _ 1 μ).integrable le_rfl |>.const_mul (c^2)).congr
      (.of_forall fun ω => by dsimp; ring)
  have hsq (i j : Fin 2) : (∫ ω : ObservationPath d,
      (ω.2 t (loadingIndex d i, loadingIndex d j))^2 ∂μ) = 1 := observationNoiseCoord_square d t _
  simp only [Matrix.smul_apply, smul_eq_mul, trueLoadingNoiseProjection_apply, mul_pow]
  change (∫ ω : ObservationPath d, ∑ i : Fin 2, ∑ j : Fin 2,
    c^2 * (ω.2 t (loadingIndex d i, loadingIndex d j))^2 ∂μ) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, hsq, mul_one]
  simp [c, div_eq_mul_inv, inv_pow]
  ring

end

end PoetFormal.DynamicMatrixFactor
