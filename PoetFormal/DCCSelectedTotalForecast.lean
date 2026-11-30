import PoetFormal.DCCRankSelectedOpenRefit
import PoetFormal.DCCTotalForecast
import PoetFormal.DCCSelectedReturnTruth

/-! Transfer the late-date error of the selected residual fit to the total
covariance estimate in equation (3.15), on the same sample. -/

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

/-- For a single factor any strictly positive DCC raw state normalizes
to correlation one. The result is exactly the fitted marginal variance. -/
theorem conditionalCovariance_scalar (v : ℝ) (hv : 0 ≤ v)
    (Q : Matrix (Fin 1) (Fin 1) ℝ) (hQ : 0 < Q 0 0) :
    conditionalCovariance (fun _ => Real.sqrt v) Q = v • 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  simp only [conditionalCovariance, diagonalScale, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hS := (Real.sqrt_pos.2 hQ).ne'
  calc
    _ = (Real.sqrt v)^2 * (Q 0 0 / (Real.sqrt (Q 0 0))^2) := by field_simp
    _ = v := by rw [Real.sq_sqrt hv, Real.sq_sqrt hQ.le, div_self hQ.ne', mul_one]

def fullBiasSelectedObservedLoading {d n : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    (w : FullBiasRankSample d n) : Fin (2+d) → ℝ :=
  scalarFactorOLS (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w)
    (signVector w.2)

def fullBiasSelectedObservedSample {d n : ℕ} (w : FullBiasRankSample d n) (k : ℕ) : ℝ :=
  if hk : k < n then signVector w.2 ⟨k, hk⟩ else 0

private theorem fullBiasSelectedProtectedLoading_error {d n : ℕ} (m : ℕ) (hn : 0 < n)
    (A g : Fin (2+d) → ℝ) (f : Fin n → ℝ) (w : FullBiasRankSample d n)
    (hMin : IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w) (signVector w.2))
        ((n : ℝ)*fullBiasMixedNoiseBound) g f) (i : Fin 2) :
    |fullBiasSelectedObservedLoading m A w (fullBiasProtectedRows d i) -
      A (fullBiasProtectedRows d i)| ≤ protectedResidualMaxError
    (fullBiasSelectedSofarProtectedResiduals m A g f w) w.1.1.1 := by
  let j : Fin n := ⟨0, hn⟩
  have hZero := (fullBiasSofar_zero_true_loading hn A (fullBiasScaledLatentLoading d m) w
    (fullBiasProtectedRows d i) (fullBiasScaledLatentLoading_protected d m i) hMin).1
  have hY := fullBiasRankObservation_protected A (fullBiasScaledLatentLoading d m) w j i
    (fullBiasScaledLatentLoading_protected d m i)
  change fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w j
      (fullBiasProtectedRows d i) = signVector w.2 j * A (fullBiasProtectedRows d i) +
      biasVaryingReturn ((j.val : ℤ)+1) w.1.1.1 i at hY
  have hError : fullBiasSelectedSofarProtectedResiduals m A g f w j i -
      biasVaryingReturn ((j.val : ℤ)+1) w.1.1.1 i = -(signVector w.2 j *
        (fullBiasSelectedObservedLoading m A w (fullBiasProtectedRows d i) -
          A (fullBiasProtectedRows d i))) := by
    simp only [fullBiasSelectedSofarProtectedResiduals, fullBiasSelectedSofarPanelResiduals,
      scalarFactorOLSResidual, Matrix.of_apply, hZero, mul_zero, sub_zero, hY,
      fullBiasSelectedObservedLoading]
    ring
  have h := protectedResidual_abs_error_le_max
    (fullBiasSelectedSofarProtectedResiduals m A g f w) w.1.1.1 j i
  rwa [hError, abs_neg, abs_mul, signVector_abs, one_mul] at h

private theorem twoLoadingOuter_error (v a : Fin 2 → ℝ) {L δ : ℝ} (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (ha : ∀ i, |a i| ≤ L) (hv : ∀ i, |v i-a i| ≤ δ) :
    ‖Matrix.vecMulVec v v - Matrix.vecMulVec a a‖ ≤ 2*δ*(2*L+δ) := by
  have hV (i : Fin 2) : |v i| ≤ δ+L := by
    calc
      |v i| = |v i - a i + a i| := by rw [sub_add_cancel]
      _ ≤ |v i - a i| + |a i| := abs_add_le ..
      _ ≤ _ := add_le_add (hv i) (ha i)
  refine (matrixTwo_opNorm_le _ (by positivity : 0 ≤ δ*(2*L+δ)) ?_).trans_eq (by ring)
  intro i j
  rw [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
    show v i*v j-a i*a j = (v i-a i)*v j + a i*(v j-a j) by ring]
  calc
    _ ≤ |(v i - a i)*v j| + |a i*(v j - a j)| := abs_add_le ..
    _ = |v i - a i| * |v j| + |a i| * |v j - a j| := by rw [abs_mul, abs_mul]
    _ ≤ δ*(δ+L)+L*δ := add_le_add
      (mul_le_mul (hv i) (hV j) (abs_nonneg _) hδ)
      (mul_le_mul (ha i) (hv j) (abs_nonneg _) hL)
    _ = _ := by ring

/-- The latent term vanishes on the two coordinates and the observable term
has an error controlled by the same residual discrepancy as in step 4b. -/
theorem fullBiasSelected_total_principal_perturbation {d n : ℕ} (m : ℕ) (hn : 2 ≤ n)
    (A g : Fin (2+d) → ℝ) (f : Fin n → ℝ) (w : FullBiasRankSample d n)
    (hMin : IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w) (signVector w.2))
        ((n : ℝ)*fullBiasMixedNoiseBound) g f)
    (θ : MarginalQmlParam) (hFit : ∀ ψ, marginalQmlLoss θ (fullBiasSelectedObservedSample w) n ≤
      marginalQmlLoss ψ (fullBiasSelectedObservedSample w) n)
    (k : ℕ) (hk : k ≤ n) (F : Matrix (Fin 1) (Fin 1) ℝ)
    (E : Matrix (Fin (2+d)) (Fin (2+d)) ℝ)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hA : ∀ i, |A (fullBiasProtectedRows d i)| ≤ L)
    (hErr : protectedResidualMaxError (fullBiasSelectedSofarProtectedResiduals m A g f w)
      w.1.1.1 ≤ δ) :
    let rows := fullBiasProtectedRows d
    let X : Matrix (Fin 1) (Fin 1) ℝ :=
      marginalQmlVariance θ (fullBiasSelectedObservedSample w) k • 1
    ‖(epoetCovariance (scalarLoadingColumn (fullBiasSelectedObservedLoading m A w))
        (scalarLoadingColumn g) X F E).submatrix rows rows -
        (Matrix.vecMulVec (A ∘ rows) (A ∘ rows) + E.submatrix rows rows)‖ ≤ 2*δ*(2*L+δ) := by
  dsimp only
  have hObs := observedUnitFactor_qml_variance_eq_one θ (fullBiasSelectedObservedSample w) hn
    (fun j hj => by simp [fullBiasSelectedObservedSample, hj, signVector_sq]) hFit k hk
  have hZero (i : Fin 2) (j : Fin 1) : scalarLoadingColumn g (fullBiasProtectedRows d i) j = 0 :=
    (fullBiasSofar_zero_true_loading (by omega) A (fullBiasScaledLatentLoading d m) w
      (fullBiasProtectedRows d i) (fullBiasScaledLatentLoading_protected d m i) hMin).1
  rw [hObs, one_smul, epoetCovariance_unitFactor_principal _ _ _ _ _ hZero,
    add_sub_add_right_eq_sub]
  apply twoLoadingOuter_error _ _ hL hδ hA
  intro i
  exact (fullBiasSelectedProtectedLoading_error m (by omega) A g f w hMin i).trans hErr

set_option maxHeartbeats 1100000 in
/-- On the same rank-selected sample, the residual lower bound survives
in the spectral norm of the full equation (3.15). The true population
principal block is specified up to almost-everywhere equality. -/
theorem fullBiasSelectedSofar_late_total_risk
    (d m : ℕ → ℕ) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
        ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDims : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 6 ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ n i, |A n (fullBiasProtectedRows (d n) i)| ≤ L)
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n i (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit n i (fun j => z j.val)) z n ≤ marginalQmlLoss θ z n)
    (fitObs : ∀ n, FullBiasRankSample (d n) n → MarginalQmlParam)
    (hFitObs : ∀ n w ψ, marginalQmlLoss (fitObs n w) (fullBiasSelectedObservedSample w) n ≤
      marginalQmlLoss ψ (fullBiasSelectedObservedSample w) n)
    (C a b : ∀ n, FullBiasRankSample (d n) n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1)
    (F : ∀ n, ℕ → FullBiasRankSample (d n) n → Matrix (Fin 1) (Fin 1) ℝ)
    (truth : ∀ n, ℕ → FullBiasRankSample (d n) n → Matrix (Fin (2+d n)) (Fin (2+d n)) ℝ)
    (hTruth : ∀ n t, 0 < t → t ≤ n+1 →
      (fun w => (truth n t w).submatrix (fullBiasProtectedRows (d n)) (fullBiasProtectedRows (d n)))
        =ᵐ[fullBiasRankSampleLaw (d n) n] fun w =>
          Matrix.vecMulVec (A n ∘ fullBiasProtectedRows (d n)) (A n ∘ fullBiasProtectedRows (d n)) +
            biasVaryingCovariance (t : ℤ) w.1.1.1) :
    let x (n : ℕ) (w : FullBiasRankSample (d n) n) :=
      fullBiasSelectedSofarPanelResiduals (m n) (A n) (g n w) (f n w) w
    let θ (n : ℕ) (w : FullBiasRankSample (d n) n) (i : Fin (2+d n)) := fit n i (fun j => x n w j i)
    ∃ K : ℕ, ∃ p > (0 : ℝ), ∀ᶠ n in atTop, ∃ t : ℕ, n+1-K < t ∧ t ≤ n+1 ∧
      p ≤ (fullBiasRankSampleLaw (d n) n).real {w | w ∉ fullBiasSelectedSofarFailure (m n) (A n) (g n) ∧
        let E := (extractedResidualBlockWithCoefficients (θ n w) (x n w)
          (C n w) (rate n) (a n w) (b n w)).covariance t
        let X : Matrix (Fin 1) (Fin 1) ℝ :=
          marginalQmlVariance (fitObs n w) (fullBiasSelectedObservedSample w) (t-1) • 1
        (1/32000 : ℝ) ≤ ‖epoetCovariance (scalarLoadingColumn (fullBiasSelectedObservedLoading (m n) (A n) w))
          (scalarLoadingColumn (g n w)) X (F n t w) E - truth n t w‖} := by
  intro x θ
  obtain ⟨K,p,hp,hRisk⟩ := fullBiasSelectedSofar_late_full_residual_principal_risk
    d m A g f hMin hDims hOrder fit hFit C a b rate hC hr hRate hAB
  let δ : ℝ := 1/(128000*(2*L+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδOne : δ ≤ 1 := by
    unfold δ
    rw [div_le_one (by positivity : 0 < 128000*(2*L+1))]
    linarith
  have hBudget : 2*δ*(2*L+δ) ≤ (1/32000 : ℝ) := by
    calc
      _ ≤ 2*δ*(2*L+1) := mul_le_mul_of_nonneg_left (add_le_add_right hδOne _) (by positivity)
      _ = (1/64000 : ℝ) := by
        unfold δ
        field_simp; ring
      _ ≤ _ := by norm_num
  let μ (n : ℕ) := fullBiasRankSampleLaw (d n) n
  let bad (n : ℕ) := {w : FullBiasRankSample (d n) n | δ ≤ protectedResidualMaxError
    (fullBiasSelectedSofarProtectedResiduals (m n) (A n) (g n w) (f n w) w) w.1.1.1}
  have hSmall : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0) := by
    have hBound := fun n hn => fullBiasSofar_protected_tail (d := d n) (T := n)
      hn (A n) (fullBiasScaledLatentLoading (d n) (m n))
      (fullBiasScaledLatentLoading_protected (d n) (m n)) (g n) (f n) (hMin n) hδ
    have hRate := (tendsto_const_div_atTop_nhds_zero_nat (2*(3/2 : ℝ)^2)).div_const (δ^2)
    simp only [div_div, zero_div] at hRate
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hRate
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hBound n hn)
    intro w hw
    obtain ⟨i,j,hij⟩ := protectedResidualMaxError_leading_event _ _ hδ hw
    exact ⟨i,j,hij⟩
  have hOften := hSmall.eventually (gt_mem_nhds (half_pos hp))
  refine ⟨K,p/2,half_pos hp,?_⟩
  filter_upwards [hRisk,hOften,hDims] with n hRisk hOften hDims
  obtain ⟨t,ht₀,ht₁,hRisk⟩ := hRisk
  let rows := fullBiasProtectedRows (d n)
  let good := (fullBiasSelectedSofarFailure (m n) (A n) (g n))ᶜ
  let E (w : FullBiasRankSample (d n) n) := (extractedResidualBlockWithCoefficients
    (θ n w) (x n w) (C n w) (rate n) (a n w) (b n w)).covariance t
  let W (w : FullBiasRankSample (d n) n) := epoetCovariance
    (scalarLoadingColumn (fullBiasSelectedObservedLoading (m n) (A n) w))
    (scalarLoadingColumn (g n w))
    (marginalQmlVariance (fitObs n w) (fullBiasSelectedObservedSample w) (t-1) • 1) (F n t w) (E w)
  let R (w : FullBiasRankSample (d n) n) := E w |>.submatrix rows rows
  let target := {w | w ∈ good ∧ (1/32000 : ℝ) ≤ ‖W w - truth n t w‖}
  let residual := {w | w ∈ good ∧ (1/16000 : ℝ) ≤ ‖R w - biasVaryingCovariance (t : ℤ) w.1.1.1‖}
  have hIncluded : residual ≤ᵐ[μ n] target ∪ bad n := by
    filter_upwards [hTruth n t (by omega) ht₁] with w hTrue hw
    by_cases hBad : w ∈ bad n
    · exact Or.inr hBad
    refine Or.inl ⟨hw.1,?_⟩
    have hPert := fullBiasSelected_total_principal_perturbation (m n) (by have := hDims.2.1; omega)
      (A n) (g n w) (f n w) w (hMin n w) (fitObs n w) (hFitObs n w)
      (t-1) (by omega) (F n t w) (E w) hL hδ.le (hA n) (le_of_lt (lt_of_not_ge hBad))
    change ‖(W w).submatrix rows rows - (Matrix.vecMulVec (A n ∘ rows) (A n ∘ rows) + R w)‖
      ≤ 2*δ*(2*L+δ) at hPert
    have hDiff : R w - biasVaryingCovariance (t : ℤ) w.1.1.1 =
        (W w - truth n t w).submatrix rows rows -
          ((W w).submatrix rows rows - (Matrix.vecMulVec (A n ∘ rows) (A n ∘ rows) + R w)) := by
      simp only [Matrix.submatrix_sub, Pi.sub_apply]
      rw [hTrue]
      abel
    have hTriangle : ‖R w - biasVaryingCovariance (t : ℤ) w.1.1.1‖ ≤
        ‖W w - truth n t w‖ + (1/32000 : ℝ) := by
      rw [hDiff]
      exact (norm_sub_le _ _).trans <| add_le_add
        (principalBlock_opNorm_le rows rows.injective _) (hPert.trans hBudget)
    have hLower := hw.2
    change (1/32000 : ℝ) ≤ ‖W w - truth n t w‖
    linarith
  have hMeasure := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hIncluded)).trans
    (measureReal_union_le (μ := μ n) target (bad n))
  change (μ n).real residual ≤ (μ n).real target + (μ n).real (bad n) at hMeasure
  change p ≤ (μ n).real residual at hRisk
  change (μ n).real (bad n) < p/2 at hOften
  refine ⟨t,ht₀,ht₁,?_⟩
  change p/2 ≤ (μ n).real target
  linarith

/-- The total-return covariance in equation (3.15) has a nonvanishing
spectral-norm error at a deterministic date in a bounded late window.
The target is conditional on the observed history of the same panel. -/
theorem fullBiasSelectedSofar_late_actual_total_risk
    (d m : ℕ → ℕ) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
        ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDims : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 6 ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ n i, |A n (fullBiasProtectedRows (d n) i)| ≤ L)
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n i (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit n i (fun j => z j.val)) z n ≤ marginalQmlLoss θ z n)
    (fitObs : ∀ n, FullBiasRankSample (d n) n → MarginalQmlParam)
    (hFitObs : ∀ n w ψ, marginalQmlLoss (fitObs n w) (fullBiasSelectedObservedSample w) n ≤
      marginalQmlLoss ψ (fullBiasSelectedObservedSample w) n)
    (C a b : ∀ n, FullBiasRankSample (d n) n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1)
    (F : ∀ n, ℕ → FullBiasRankSample (d n) n → Matrix (Fin 1) (Fin 1) ℝ) :
    let x (n : ℕ) (w : FullBiasRankSample (d n) n) :=
      fullBiasSelectedSofarPanelResiduals (m n) (A n) (g n w) (f n w) w
    let θ (n : ℕ) (w : FullBiasRankSample (d n) n) (i : Fin (2+d n)) := fit n i (fun j => x n w j i)
    ∃ K : ℕ, ∃ p > (0 : ℝ), ∀ᶠ n in atTop, ∃ t : ℕ, n+1-K < t ∧ t ≤ n+1 ∧
      p ≤ (fullBiasRankSampleLaw (d n) n).real {w | w ∉ fullBiasSelectedSofarFailure (m n) (A n) (g n) ∧
        let E := (extractedResidualBlockWithCoefficients (θ n w) (x n w)
          (C n w) (rate n) (a n w) (b n w)).covariance t
        let X : Matrix (Fin 1) (Fin 1) ℝ :=
          marginalQmlVariance (fitObs n w) (fullBiasSelectedObservedSample w) (t-1) • 1
        let Vtrue := fullBiasRankReturnConditionalCovariance (A n)
          (fullBiasScaledLatentLoading (d n) (m n)) (t-1) w
        (1/32000 : ℝ) ≤ ‖epoetCovariance (scalarLoadingColumn (fullBiasSelectedObservedLoading (m n) (A n) w))
          (scalarLoadingColumn (g n w)) X (F n t w) E - Vtrue‖} := by
  refine fullBiasSelectedSofar_late_total_risk d m A g f hMin hDims hOrder hL hA fit hFit
    fitObs hFitObs C a b rate hC hr hRate hAB F
    (fun n t => fullBiasRankReturnConditionalCovariance (A n)
      (fullBiasScaledLatentLoading (d n) (m n)) (t-1)) ?_
  intro n t ht htN
  have h := fullBiasRankReturnConditionalCovariance_principal (T := n) (A n)
    (fullBiasScaledLatentLoading (d n) (m n)) (t-1) (by omega)
    (fullBiasScaledLatentLoading_protected (d n) (m n))
  have hOne : (t-1)+1 = t := by omega
  have hDate : ((↑(t-1 : ℕ) : ℤ)+1) = (t : ℤ) := by exact_mod_cast hOne
  rwa [hDate] at h

end
end PoetFormal.DCC
