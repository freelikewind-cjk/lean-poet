import PoetFormal.DynamicMatrixFactorTIPUP
import PoetFormal.DynamicMatrixFactorObservedEstimator
import PoetFormal.PCAMeasurable

/-! The measurable rank-two left singular frame of the matrix supplied to
TIPUP, and its Frobenius variational property. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius BigOperators Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

private abbrev TipupMatrix (d : ℕ) := Matrix (Fin (d+2)) (Fin (d+2)) ℝ

/-- All left singular directions, ordered by decreasing squared singular value. -/
private def tipupLeftBasis {d : ℕ} (M : TipupMatrix d) : TipupMatrix d :=
  Matrix.of fun i j => timeEigenbasis Mᵀ j i

/-- A fixed measurable tie rule for the first two left singular vectors. -/
def tipupLeftRankTwo {d : ℕ} (M : TipupMatrix d) : Matrix (Fin (d+2)) (Fin 2) ℝ :=
  Matrix.of fun i j => tipupLeftBasis M i (loadingIndex d j)

def tipupLeftValues {d : ℕ} (M : TipupMatrix d) (i : Fin (d+2)) : ℝ :=
  ((d+2 : ℕ) : ℝ) * timeEigenvalues Mᵀ i

theorem tipupLeftValues_antitone {d : ℕ} (M : TipupMatrix d) : Antitone (tipupLeftValues M) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (timeEigenvalues_antitone Mᵀ hij) (by positivity)

private theorem tipupLeftBasis_orthonormal {d : ℕ} (M : TipupMatrix d) :
    (tipupLeftBasis M)ᵀ * tipupLeftBasis M = 1 := by
  ext i j
  have hb := (timeEigenbasis Mᵀ).inner_eq_ite i j
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hb
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, tipupLeftBasis, Matrix.of_apply,
    Matrix.one_apply, mul_comm] using hb

theorem tipupLeftRankTwo_orthonormal {d : ℕ} (M : TipupMatrix d) :
    (tipupLeftRankTwo M)ᵀ * tipupLeftRankTwo M = 1 := by
  ext i j
  have h := congrArg (fun A : TipupMatrix d => A (loadingIndex d i) (loadingIndex d j))
    (tipupLeftBasis_orthonormal M)
  simpa only [tipupLeftRankTwo, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply, (loadingIndex_injective d).eq_iff] using h

private theorem tipupLeftBasis_eigen {d : ℕ} (M : TipupMatrix d) :
    (M*Mᵀ) * tipupLeftBasis M = tipupLeftBasis M * Matrix.diagonal (tipupLeftValues M) := by
  let c : ℝ := ((d+2 : ℕ) : ℝ)
  have hc : c ≠ 0 := by dsimp only [c]; positivity
  have hGram : M*Mᵀ = c • timeGram Mᵀ := by
    change M*Mᵀ = c • (c⁻¹ • ((Mᵀ)ᵀ*Mᵀ))
    rw [Matrix.transpose_transpose, smul_smul, mul_inv_cancel₀ hc, one_smul]
  ext i j
  have h := canonicalEigenbasis_eigen (Matrix.toEuclideanCLM (n := Fin (d+2)) (𝕜 := ℝ) (timeGram Mᵀ))
    (timeGramSymmetric Mᵀ) (by simp) (EuclideanSpace.basisFun (Fin (d+2)) ℝ) j
  have hij := congrArg (fun v : EuclideanSpace ℝ (Fin (d+2)) => v i) h
  change (∑ k, timeGram Mᵀ i k * timeEigenbasis Mᵀ j k) =
    timeEigenvalues Mᵀ j * timeEigenbasis Mᵀ j i at hij
  rw [Matrix.mul_diagonal, hGram, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, tipupLeftBasis, Matrix.of_apply,
    tipupLeftValues, hij]
  dsimp only [c]
  ring

private theorem tipupLeftBasis_spectral {d : ℕ} (M : TipupMatrix d) :
    M*Mᵀ = tipupLeftBasis M * Matrix.diagonal (tipupLeftValues M) * (tipupLeftBasis M)ᵀ := by
  have hRight := mul_eq_one_comm.mp (tipupLeftBasis_orthonormal M)
  rw [← tipupLeftBasis_eigen M, Matrix.mul_assoc, hRight, Matrix.mul_one]

theorem tipupLeftRankTwo_eigen {d : ℕ} (M : TipupMatrix d) :
    (M*Mᵀ)*tipupLeftRankTwo M =
      tipupLeftRankTwo M * Matrix.diagonal (fun j => tipupLeftValues M (loadingIndex d j)) := by
  ext i j
  have h := congrArg (fun A : TipupMatrix d => A i (loadingIndex d j)) (tipupLeftBasis_eigen M)
  change ((M*Mᵀ)*tipupLeftBasis M) i (loadingIndex d j) =
    (tipupLeftBasis M * Matrix.diagonal (tipupLeftValues M)) i (loadingIndex d j) at h
  rw [Matrix.mul_diagonal] at h ⊢
  simpa only [tipupLeftRankTwo, Matrix.mul_apply, Matrix.of_apply] using h

theorem tipupLeftRankTwo_measurable {d : ℕ} :
    Measurable (tipupLeftRankTwo (d := d)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ((WithLp.measurable_ofLp 2 (Fin (d+2) → ℝ)).comp
    ((timeEigenbasis_measurable (p := d+2) (loadingIndex d j)).comp
      (matrix_transpose_measurable _ measurable_id))).eval (a := i)

private theorem rankTwo_weighted_sum_le {d : ℕ} (ev w : Fin (d+2) → ℝ)
    (hsort : Antitone ev) (hlo : ∀ i, 0 ≤ w i) (hhi : ∀ i, w i ≤ 1) (hsum : ∑ i, w i = 2) :
    ∑ i, ev i*w i ≤ ev (loadingIndex d 0)+ev (loadingIndex d 1) := by
  let i₀ := loadingIndex d 0
  let i₁ := loadingIndex d 1
  have hhead : ev i₁ ≤ ev i₀ := hsort (by change (0 : ℕ) ≤ 1; omega)
  have hterm (i : Fin (d+2)) : (ev i-ev i₁)*w i ≤ if i = i₀ then ev i₀-ev i₁ else 0 := by
    by_cases h : i = i₀
    · subst i
      simp only [ite_true]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hhead) (sub_nonneg.mpr (hhi i₀))]
    · have hi : i₁ ≤ i := by
        have hn : i.val ≠ 0 := fun he => h (Fin.ext he)
        change 1 ≤ i.val
        omega
      simp only [h, ite_false]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsort hi)) (hlo i)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at h
  change ∑ i, ev i*w i ≤ ev i₀+ev i₁
  linarith only [h]

private theorem rankTwo_projection_weights {d : ℕ} (B : Matrix (Fin (d+2)) (Fin 2) ℝ)
    (hB : Bᵀ*B = 1) :
    let P := B*Bᵀ
    (∀ i, 0 ≤ P i i) ∧ (∀ i, P i i ≤ 1) ∧ (∑ i, P i i = 2) := by
  let P := B*Bᵀ
  have hsym : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hsq : P*P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᵀ B, hB, Matrix.one_mul]
  have hn (i : Fin (d+2)) : 0 ≤ P i i := by
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
    exact Finset.sum_nonneg fun j _ => sq_nonneg (B i j)
  refine ⟨hn, fun i => ?_, ?_⟩
  · have he := congrArg (fun A : TipupMatrix d => A i i) hsq
    change ∑ j, P i j * P j i = P i i at he
    have ht (j : Fin (d+2)) : P j i = P i j :=
      congrArg (fun A : TipupMatrix d => A i j) hsym
    simp_rw [ht, ← pow_two] at he
    have hle : (P i i)^2 ≤ P i i := he ▸
      (Finset.single_le_sum (fun j _ => sq_nonneg (P i j)) (Finset.mem_univ i))
    by_contra! h
    nlinarith only [h, hle, mul_pos (sub_pos.mpr h) (zero_lt_one.trans h)]
  · change P.trace = 2
    rw [show P = B*Bᵀ from rfl, Matrix.trace_mul_comm, hB, Matrix.trace_one]
    norm_num

private theorem rankTwo_residual_sq {d : ℕ} (M : TipupMatrix d)
    (U : Matrix (Fin (d+2)) (Fin 2) ℝ) (hU : Uᵀ*U = 1) :
    ‖M-(U*Uᵀ)*M‖^2 = ‖M‖^2 - (Uᵀ*(M*Mᵀ)*U).trace := by
  let P := U*Uᵀ
  let Q := 1-P
  have hPs : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hP2 : P*P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have hQs : Qᵀ = Q := by simp [Q, Matrix.transpose_sub, hPs]
  have hQ2 : Q*Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hP2]
    abel
  rw [show M-P*M = Q*M by simp [Q, Matrix.sub_mul], ← matrixFrobenius_eq_norm,
    ← matrixFrobenius_eq_norm M, ← trace_transpose_mul_eq_energy, ← trace_transpose_mul_eq_energy,
    Matrix.transpose_mul, hQs, Matrix.mul_assoc Mᵀ Q, ← Matrix.mul_assoc Q Q, hQ2]
  simp only [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub]
  congr 1
  calc
    (Mᵀ*(P*M)).trace = ((P*M)*Mᵀ).trace := Matrix.trace_mul_comm _ _
    _ = ((U*Uᵀ)*(M*Mᵀ)).trace := by simp only [P, Matrix.mul_assoc]
    _ = (Uᵀ*(M*Mᵀ)*U).trace := by rw [Matrix.mul_assoc U Uᵀ, Matrix.trace_mul_comm]

/-- The rank-two left singular frame minimizes the projection residual used in the TIPUP bound. -/
theorem tipupLeftRankTwo_residual_le {d : ℕ} (M : TipupMatrix d)
    (U : Matrix (Fin (d+2)) (Fin 2) ℝ) (hU : Uᵀ*U = 1) :
    let V := tipupLeftRankTwo M
    ‖M-(V*Vᵀ)*M‖ ≤ ‖M-(U*Uᵀ)*M‖ := by
  let V := tipupLeftRankTwo M
  let W := tipupLeftBasis M
  let ev := tipupLeftValues M
  let B := Wᵀ*U
  have hW := tipupLeftBasis_orthonormal M
  have hWV : W*Wᵀ = 1 := mul_eq_one_comm.mp hW
  have hB : Bᵀ*B = 1 := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᵀ, hWV, Matrix.one_mul, hU]
  let w (i : Fin (d+2)) := (B*Bᵀ) i i
  have hweights := rankTwo_projection_weights B hB
  have hMax := rankTwo_weighted_sum_le ev w (tipupLeftValues_antitone M)
    hweights.1 hweights.2.1 hweights.2.2
  have hUtrace : (Uᵀ*(M*Mᵀ)*U).trace = ∑ i, ev i*w i := by
    rw [tipupLeftBasis_spectral M]
    have he : Uᵀ*(W*Matrix.diagonal ev*Wᵀ)*U = Bᵀ*(Matrix.diagonal ev*B) := by
      simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    change (Uᵀ*(W*Matrix.diagonal ev*Wᵀ)*U).trace = _
    rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace]
    simp only [Matrix.diagonal_mul, Matrix.diag_apply, w]
  have hVtrace : (Vᵀ*(M*Mᵀ)*V).trace = ev (loadingIndex d 0)+ev (loadingIndex d 1) := by
    rw [Matrix.mul_assoc, tipupLeftRankTwo_eigen M, ← Matrix.mul_assoc,
      tipupLeftRankTwo_orthonormal M, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_two]
  change ‖M-(V*Vᵀ)*M‖ ≤ ‖M-(U*Uᵀ)*M‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rankTwo_residual_sq M V (tipupLeftRankTwo_orthonormal M), rankTwo_residual_sq M U hU,
    hUtrace, hVtrace]
  exact sub_le_sub_left hMax _

/-- The bound applies directly to the two left singular vectors selected from the input. -/
theorem tipupLeftRankTwo_loadingSpace_error_le {d : ℕ} (M : TipupMatrix d)
    (U : Matrix (Fin (d+2)) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hU : Uᵀ*U = 1) (hK : IsUnit K.det) :
    let V := tipupLeftRankTwo M
    ‖U-(V*Vᵀ)*U‖ ≤ 2*‖M-U*K*Uᵀ‖*‖U‖*‖K⁻¹‖ :=
  tipup_loadingSpace_error_le U (tipupLeftRankTwo M) K M hU
    (tipupLeftRankTwo_orthonormal M) hK (tipupLeftRankTwo_residual_le M U hU)

/-- Han et al. Algorithm 1 initialization, with one lag and known ranks two. -/
def gaussianTIPUPInitialLoading (columns : Bool) (T : ℕ) (ω : ObservationPath T) :
    Matrix (Fin (T+2)) (Fin 2) ℝ :=
  let X := observedTIPUPMode columns T ω
  tipupLeftRankTwo (tipupLagOneCrossMoment X X T)

theorem gaussianTIPUPInitialLoading_orthonormal (columns : Bool) (T : ℕ) (ω : ObservationPath T) :
    (gaussianTIPUPInitialLoading columns T ω)ᵀ * gaussianTIPUPInitialLoading columns T ω = 1 :=
  tipupLeftRankTwo_orthonormal _

private theorem tipupStatistic_measurable {Ω : Type*} [MeasurableSpace Ω] {d e : ℕ}
    (X : ℕ → Ω → Matrix (Fin d) (Fin e) ℝ) (T : ℕ) (hX : ∀ t, Measurable (X t)) :
    Measurable (fun ω => tipupLagOneCrossMoment (fun t => X t ω) (fun t => X t ω) T) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  simp only [tipupLagOneCrossMoment, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact (Finset.measurable_sum _ fun t _ => Matrix.measurable_apply.comp
    (matrix_mul_measurable _ _ (hX _) (matrix_transpose_measurable _ (hX _)))).const_mul _

theorem observedTIPUPMode_measurable (columns : Bool) (T t : ℕ) :
    Measurable (fun ω : ObservationPath T => observedTIPUPMode columns T ω t) := by
  have hF : Measurable (fun ω : ObservationPath T => factorMatrix (fun i => gaussianFactor t i ω.1)) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    exact (gaussianFactor_measurable _ _).comp measurable_fst
  have hS := matrix_mul_measurable _ (fun _ : ObservationPath T => (coordinateLoading T)ᵀ)
    (matrix_mul_measurable (fun _ : ObservationPath T => coordinateLoading T) _ measurable_const hF)
    measurable_const
  have hO : Measurable (fun ω : ObservationPath T => observedMatrix T t ω) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [observedMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hN : Measurable (fun ω : ObservationPath T => ω.2 t (i,j)) :=
      (measurable_pi_apply (i,j)).comp ((measurable_pi_apply t).comp measurable_snd)
    exact ((Matrix.measurable_apply.comp hS).const_mul _).add hN
  cases columns
  · exact hO
  · exact matrix_transpose_measurable _ hO

/-- The first-stage loading is a measurable function of the sample. -/
theorem gaussianTIPUPInitialLoading_measurable (columns : Bool) (T : ℕ) :
    Measurable (gaussianTIPUPInitialLoading columns T) :=
  tipupLeftRankTwo_measurable.comp
    (tipupStatistic_measurable (fun t ω => observedTIPUPMode columns T ω t) T
      (observedTIPUPMode_measurable columns T))

def tipupSignalStatistic (columns : Bool) (T : ℕ) (ω : GaussianSeedPath) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let F (t : ℕ) := tipupFactorMode columns (fun i => gaussianFactor t i ω)
  tipupLagOneCrossMoment F F T

private theorem tipupSignalStatistic_measurable (columns : Bool) (T : ℕ) :
    Measurable (tipupSignalStatistic columns T) := by
  let F (t : ℕ) (ω : GaussianSeedPath) := tipupFactorMode columns (fun i => gaussianFactor t i ω)
  have hF (t : ℕ) : Measurable (F t) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [F, tipupFactorMode_apply]
    exact gaussianFactor_measurable t _
  exact tipupStatistic_measurable F T hF

theorem tipupSignalStatistic_observation_converges (columns : Bool) :
    ObservationConvergesInProbability (fun T (ω : ObservationPath T) => tipupSignalStatistic columns T ω.1)
      (tipupLagMomentContraction columns (gaussianGammaLag 1)) := by
  intro ε hε
  refine (tendstoInMeasure_iff_measureReal_dist.mp (gaussianTIPUP_signal_sample_tendsto columns) ε hε).congr
    fun T => ?_
  apply (observationLaw_real_preimage_fst (T := T) (A :=
    {ω | ε ≤ dist (tipupSignalStatistic columns T ω)
      (tipupLagMomentContraction columns (gaussianGammaLag 1))}) ?_).symm
  have hm : Measurable (fun ω => dist (tipupSignalStatistic columns T ω)
      (tipupLagMomentContraction columns (gaussianGammaLag 1))) := by
    simp_rw [dist_eq_norm_sub, ← matrixFrobenius_eq_norm, matrixFrobenius, matrixEntrySquareSum,
      Matrix.sub_apply]
    exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((Matrix.measurable_apply.comp (tipupSignalStatistic_measurable columns T)).sub_const _).pow_const 2).sqrt
  exact measurableSet_le measurable_const hm

/-- Frobenius perturbations around the embedded signal give the same rate for the
selected loading space, even when the SVD is computed before normalization. -/
theorem tipupLeftRankTwo_space_rate (columns : Bool)
    (M : (T : ℕ) → ObservationPath T → TipupMatrix T)
    (hY : BoundedInProbability observationLaw (fun T ω =>
      let U := coordinateLoading T
      (T : ℝ)*‖((((T+2 : ℕ) : ℝ)⁻¹)^2) • M T ω -
        U*tipupSignalStatistic columns T ω.1*Uᵀ‖)) :
    BoundedInProbability observationLaw (fun T ω =>
      let V := tipupLeftRankTwo (M T ω)
      let U := coordinateLoading T
      (T : ℝ)*‖U-(V*Vᵀ)*U‖) := by
  let G := tipupLagMomentContraction columns (gaussianGammaLag 1)
  have hG : G.det ≠ 0 := isUnit_iff_ne_zero.mp (gaussianTIPUP_population_signal_invertible columns)
  have hDet : ContinuousAt (fun A : Matrix (Fin 2) (Fin 2) ℝ => A.det) G :=
    continuous_id.matrix_det.continuousAt
  have hInv : ContinuousAt (Inv.inv : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) G := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hG
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.continuousAt_iff.mp hDet |G.det| (abs_pos.mpr hG)
  obtain ⟨r₂,hr₂,h₂⟩ := Metric.continuousAt_iff.mp hInv 1 one_pos
  let r := min r₁ r₂
  let C := ‖G⁻¹‖+1
  have hr : 0 < r := lt_min hr₁ hr₂
  have hC : 0 < C := by positivity
  let K (T : ℕ) (ω : ObservationPath T) := tipupSignalStatistic columns T ω.1
  have hNear (A : Matrix (Fin 2) (Fin 2) ℝ) (h : dist A G < r) :
      IsUnit A.det ∧ ‖A⁻¹‖ ≤ C := by
    have ha := h₁ (h.trans_le (min_le_left _ _))
    have hb := h₂ (h.trans_le (min_le_right _ _))
    refine ⟨isUnit_iff_ne_zero.mpr (fun hn => ?_), ?_⟩
    · simp only [hn,Real.dist_eq,zero_sub,abs_neg,lt_self_iff_false] at ha
    · rw [dist_eq_norm_sub] at hb
      exact (norm_le_norm_sub_add _ _).trans
        (by simpa only [C, add_comm] using (add_le_add hb.le (le_refl ‖G⁻¹‖)))
  let Y (T : ℕ) (ω : ObservationPath T) :=
    let U := coordinateLoading T
    (T : ℝ)*‖((((T+2 : ℕ) : ℝ)⁻¹)^2) • M T ω-U*K T ω*Uᵀ‖
  intro δ hδ
  have hδ₂ : 0 < δ/2 := by positivity
  obtain ⟨a,ha,hTail⟩ := hY (δ/2) hδ₂
  have hK := tipupSignalStatistic_observation_converges columns r hr
  have hBad : ∀ᶠ T in atTop, (observationLaw T).real {ω | r ≤ dist (K T ω) G} ≤ δ/2 :=
    (hK.eventually_lt_const hδ₂).mono fun _ h => h.le
  refine ⟨4*C*a, by positivity, ?_⟩
  filter_upwards [hTail,hBad] with T hT₁ hT₂
  let U := coordinateLoading T
  have hU : Uᵀ*U = 1 := coordinateLoading_orthonormal T
  have hUbound : ‖U‖ ≤ 2 := by
    have he : ‖U‖^2 = 2 := by
      rw [← matrixFrobenius_eq_norm, ← trace_transpose_mul_eq_energy, hU, Matrix.trace_one]
      norm_num
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [he]
    norm_num
  let A := {ω | a < |Y T ω|}
  let B := {ω | r ≤ dist (K T ω) G}
  have hsub : {ω | 4*C*a < |(T : ℝ)*‖U-(tipupLeftRankTwo (M T ω)*
      (tipupLeftRankTwo (M T ω))ᵀ)*U‖|} ⊆ A ∪ B := by
    intro ω hw
    by_contra! hn
    simp only [Set.mem_union, not_or, A, B, Set.mem_ofPred_eq, not_lt, not_le] at hn
    obtain ⟨hdet,hinv⟩ := hNear _ hn.2
    let H := M T ω
    let c : ℝ := (((T+2 : ℕ) : ℝ)⁻¹)^2
    let V := tipupLeftRankTwo H
    have hBest : ‖c • H-(V*Vᵀ)*(c • H)‖ ≤ ‖c • H-(U*Uᵀ)*(c • H)‖ := by
      simp only [Matrix.mul_smul, ← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_left (tipupLeftRankTwo_residual_le H U hU) (norm_nonneg c)
    have h := tipup_loadingSpace_error_le U V (K T ω) (c • H) hU
      (tipupLeftRankTwo_orthonormal H) hdet hBest
    have hE := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
    have hbound : (T : ℝ)*‖U-(V*Vᵀ)*U‖ ≤ 4*C*a := by
      calc
        _ ≤ 2*Y T ω*‖U‖*‖(K T ω)⁻¹‖ := by
          convert hE using 1
          dsimp only [Y, H, c, U]
          ring
        _ ≤ 2*a*2*C := by
          have hnY : Y T ω ≤ a := (le_abs_self _).trans hn.1
          have hpY : 0 ≤ Y T ω := by dsimp only [Y]; positivity
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnY (by norm_num)) hUbound
            (norm_nonneg _) (by positivity)) hinv (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact (not_lt_of_ge hbound) (by
      simpa only [Set.mem_ofPred_eq, V, H,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))] using hw)
  have hδsplit : δ/2+δ/2 = δ := by ring
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (hδsplit ▸ add_le_add hT₁ hT₂))

/-- The actual left singular loading at initialization misses the true loading space by
O_P(1/T) in Frobenius norm, in both mode orientations. -/
theorem gaussianTIPUPInitialLoading_space_rate (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      let V := gaussianTIPUPInitialLoading columns T ω
      let U := coordinateLoading T
      (T : ℝ)*‖U-(V*Vᵀ)*U‖) :=
  tipupLeftRankTwo_space_rate columns (fun T ω =>
    let X := observedTIPUPMode columns T ω
    tipupLagOneCrossMoment X X T) (gaussianTIPUP_remainder_boundedInProbability columns)

private theorem tipupLoadingProjector_properties {d : ℕ} (U : Matrix (Fin (d+2)) (Fin 2) ℝ)
    (hU : Uᵀ*U = 1) :
    let P := U*Uᵀ
    Pᵀ = P ∧ P*P = P ∧ P.trace = 2 := by
  refine ⟨by simp [Matrix.transpose_mul], ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul]
  · rw [Matrix.trace_mul_comm,hU,Matrix.trace_one]
    norm_num

/-- For equal rank-2 spaces the squared distance between projectors is twice the
squared error of a basis after projection onto the other space. -/
theorem tipupLoadingProjector_sq_error {d : ℕ}
    (U V : Matrix (Fin (d+2)) (Fin 2) ℝ) (hU : Uᵀ*U = 1) (hV : Vᵀ*V = 1) :
    ‖U*Uᵀ-V*Vᵀ‖^2 = 2*‖U-(V*Vᵀ)*U‖^2 := by
  let P := U*Uᵀ
  let Q := V*Vᵀ
  obtain ⟨hPt,hPP,hPtr⟩ := tipupLoadingProjector_properties U hU
  obtain ⟨hQt,hQQ,hQtr⟩ := tipupLoadingProjector_properties V hV
  change Pᵀ = P at hPt
  change Qᵀ = Q at hQt
  change P*P = P at hPP
  change Q*Q = Q at hQQ
  change P.trace = 2 at hPtr
  change Q.trace = 2 at hQtr
  change ‖P-Q‖^2 = 2*‖U-Q*U‖^2
  simp_rw [← matrixFrobenius_eq_norm, ← trace_transpose_mul_eq_energy]
  have hPQ : (P*Q).trace = (Uᵀ*Q*U).trace := by
    change ((U*Uᵀ)*Q).trace = _
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  have hQP : (Q*P).trace = (Uᵀ*Q*U).trace := (Matrix.trace_mul_comm _ _).trans hPQ
  have hfit : (U-Q*U)ᵀ*(U-Q*U) = 1-Uᵀ*Q*U := by
    have he : Uᵀ*Q*(Q*U) = Uᵀ*Q*U := by
      rw [Matrix.mul_assoc Uᵀ Q,← Matrix.mul_assoc Q Q,hQQ,← Matrix.mul_assoc Uᵀ Q]
    simp only [Matrix.transpose_sub,Matrix.transpose_mul,hQt,Matrix.sub_mul,Matrix.mul_sub,hU,he]
    simp only [Matrix.mul_assoc]
    abel
  rw [hfit,Matrix.transpose_sub,hPt,hQt]
  simp only [Matrix.sub_mul,Matrix.mul_sub,hPP,hQQ,Matrix.trace_sub,hPtr,hQtr,hPQ,hQP,
    Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem tipupLoading_projector_rate
    (load : (T : ℕ) → ObservationPath T → Matrix (Fin (T+2)) (Fin 2) ℝ)
    (hOrth : ∀ T ω, (load T ω)ᵀ*load T ω = 1)
    (hRate : BoundedInProbability observationLaw (fun T ω =>
      let V := load T ω
      let U := coordinateLoading T
      (T : ℝ)*‖U-(V*Vᵀ)*U‖)) :
    BoundedInProbability observationLaw (fun T ω =>
      let V := load T ω
      let U := coordinateLoading T
      (T : ℝ)*‖U*Uᵀ-V*Vᵀ‖) := by
  intro δ hδ
  obtain ⟨a,ha,h⟩ := hRate δ hδ
  refine ⟨2*a,by positivity,?_⟩
  filter_upwards [h] with T hT
  refine (measureReal_mono (μ := observationLaw T) ?_ (measure_ne_top _ _)).trans hT
  intro ω hw
  let U := coordinateLoading T
  let V := load T ω
  have he := tipupLoadingProjector_sq_error U V (coordinateLoading_orthonormal T) (hOrth T ω)
  have hle : ‖U*Uᵀ-V*Vᵀ‖ ≤ 2*‖U-(V*Vᵀ)*U‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [he]
    nlinarith only [sq_nonneg ‖U-(V*Vᵀ)*U‖]
  have hh := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  change 2*a < |(T : ℝ)*‖U*Uᵀ-V*Vᵀ‖| at hw
  change a < |(T : ℝ)*‖U-(V*Vᵀ)*U‖|
  rw [abs_of_nonneg (by positivity)] at hw ⊢
  linarith only [hw,hh]

theorem gaussianTIPUPInitialLoading_projector_rate (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      let V := gaussianTIPUPInitialLoading columns T ω
      let U := coordinateLoading T
      (T : ℝ)*‖U*Uᵀ-V*Vᵀ‖) :=
  tipupLoading_projector_rate (gaussianTIPUPInitialLoading columns)
    (gaussianTIPUPInitialLoading_orthonormal columns) (gaussianTIPUPInitialLoading_space_rate columns)

/-- Changing the opposite-mode projector changes an iTIPUP input by at most its own
Frobenius error times the average product of the two observation norms. -/
theorem tipupProjectedInput_sub_le {d e r : ℕ}
    (X : ℕ → Matrix (Fin d) (Fin e) ℝ)
    (V W : Matrix (Fin e) (Fin r) ℝ) (T : ℕ) :
    ‖tipupLagOneCrossMoment (fun t => X t*V) (fun t => X t*V) T -
      tipupLagOneCrossMoment (fun t => X t*W) (fun t => X t*W) T‖ ≤
      ‖V*Vᵀ-W*Wᵀ‖ * ((((T-1 : ℕ) : ℝ)⁻¹) *
        ∑ t ∈ Finset.range (T-1), ‖X (t+1)‖*‖X (t+2)‖) := by
  let D := V*Vᵀ-W*Wᵀ
  let c : ℝ := ((T-1 : ℕ) : ℝ)⁻¹
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have he (t : ℕ) : (X (t+1)*V)*(X (t+2)*V)ᵀ - (X (t+1)*W)*(X (t+2)*W)ᵀ =
      X (t+1)*D*(X (t+2))ᵀ := by
    simp only [D, Matrix.transpose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  simp only [tipupLagOneCrossMoment, ← smul_sub, ← Finset.sum_sub_distrib, he, norm_smul,
    Real.norm_eq_abs]
  change |c| * ‖∑ t ∈ Finset.range (T-1), X (t+1)*D*(X (t+2))ᵀ‖ ≤
    ‖D‖*(c*∑ t ∈ Finset.range (T-1), ‖X (t+1)‖*‖X (t+2)‖)
  rw [abs_of_nonneg hc]
  calc
    _ ≤ c * ∑ t ∈ Finset.range (T-1), ‖X (t+1)*D*(X (t+2))ᵀ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
    _ ≤ c * ∑ t ∈ Finset.range (T-1), ‖D‖*(‖X (t+1)‖*‖X (t+2)‖) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) hc
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      rw [Matrix.frobenius_norm_transpose, ← mul_assoc, mul_comm ‖D‖]
      exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- One sweep of matrix iTIPUP. The row update uses the old column loading and the
column update then uses the newly fitted row loading, as in Algorithm 1. -/
def gaussianTIPUPOneSweep (T : ℕ) (ω : ObservationPath T) :
    Matrix (Fin (T+2)) (Fin 2) ℝ × Matrix (Fin (T+2)) (Fin 2) ℝ :=
  let column₀ := gaussianTIPUPInitialLoading true T ω
  let X (t : ℕ) := observedTIPUPMode false T ω t * column₀
  let row₁ := tipupLeftRankTwo (tipupLagOneCrossMoment X X T)
  let Y (t : ℕ) := observedTIPUPMode true T ω t * row₁
  (row₁, tipupLeftRankTwo (tipupLagOneCrossMoment Y Y T))

theorem gaussianTIPUPOneSweep_orthonormal (T : ℕ) (ω : ObservationPath T) :
    let V := gaussianTIPUPOneSweep T ω
    V.1ᵀ*V.1 = 1 ∧ V.2ᵀ*V.2 = 1 :=
  ⟨tipupLeftRankTwo_orthonormal _, tipupLeftRankTwo_orthonormal _⟩

theorem gaussianTIPUPOneSweep_measurable (T : ℕ) : Measurable (gaussianTIPUPOneSweep T) := by
  let X (t : ℕ) (ω : ObservationPath T) :=
    observedTIPUPMode false T ω t * gaussianTIPUPInitialLoading true T ω
  have hX (t : ℕ) : Measurable (X t) := matrix_mul_measurable _ _
    (observedTIPUPMode_measurable false T t) (gaussianTIPUPInitialLoading_measurable true T)
  let row (ω : ObservationPath T) := tipupLeftRankTwo
    (tipupLagOneCrossMoment (fun t => X t ω) (fun t => X t ω) T)
  have hrow : Measurable row := tipupLeftRankTwo_measurable.comp (tipupStatistic_measurable X T hX)
  let Y (t : ℕ) (ω : ObservationPath T) := observedTIPUPMode true T ω t * row ω
  have hY (t : ℕ) : Measurable (Y t) := matrix_mul_measurable _ _
    (observedTIPUPMode_measurable true T t) hrow
  exact hrow.prodMk (tipupLeftRankTwo_measurable.comp (tipupStatistic_measurable Y T hY))

end
end PoetFormal.DynamicMatrixFactor
