import PoetFormal.DCCExtractedOpenRisk
import PoetFormal.DCCRankSelectedSofar
import PoetFormal.DCCBiasPrincipalBlock
import PoetFormal.DCCJointObservedTruth

/-! The rank selector, SOFAR, marginal fits and residual forecast are
evaluated on the same full stochastic panel. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

private def protectedResidualErrorValues {n : ℕ} (x : Fin n → Fin 2 → ℝ) (w : SeedPath 3) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.univ : Finset (Fin n × Fin 2)).image fun p =>
    |x p.1 p.2-biasVaryingReturn ((p.1.val : ℤ)+1) w p.2|)

private theorem protectedResidualErrorValues_nonempty {n : ℕ} (x : Fin n → Fin 2 → ℝ) (w : SeedPath 3) :
    (protectedResidualErrorValues x w).Nonempty := by
  classical
  unfold protectedResidualErrorValues
  exact Finset.insert_nonempty _ _

def protectedResidualMaxError {n : ℕ} (x : Fin n → Fin 2 → ℝ) (w : SeedPath 3) : ℝ :=
  (protectedResidualErrorValues x w).max' (protectedResidualErrorValues_nonempty x w)

theorem protectedResidualMaxError_nonneg {n : ℕ} (x : Fin n → Fin 2 → ℝ) (w : SeedPath 3) :
    0 ≤ protectedResidualMaxError x w := by
  classical
  apply Finset.le_max'
  simp [protectedResidualErrorValues]

theorem protectedResidual_abs_error_le_max {n : ℕ} (x : Fin n → Fin 2 → ℝ) (w : SeedPath 3)
    (j : Fin n) (i : Fin 2) :
    |x j i-biasVaryingReturn ((j.val : ℤ)+1) w i| ≤ protectedResidualMaxError x w := by
  classical
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩)

theorem protectedResidualMaxError_leading_event {n : ℕ} (x : Fin n → Fin 2 → ℝ) (w : SeedPath 3)
    {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ protectedResidualMaxError x w) :
    ∃ (i : Fin 2) (j : Fin n), δ ≤ |x j i-biasVaryingReturn ((j.val : ℤ)+1) w i| := by
  classical
  have hh : protectedResidualMaxError x w ∈ protectedResidualErrorValues x w := Finset.max'_mem _ _
  unfold protectedResidualErrorValues at hh
  rcases Finset.mem_insert.mp hh with h₀ | hI
  · exact False.elim ((not_le_of_gt hδ) (h.trans_eq h₀))
  · obtain ⟨⟨j,i⟩,_,he⟩ := Finset.mem_image.mp hI
    exact ⟨i,j, h.trans_eq he.symm⟩

/-- The coordinates entering step 4b after observable OLS and the selected
rank-one SOFAR fit. -/
def fullBiasSelectedSofarPanelResiduals {d n : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    (g : Fin (2+d) → ℝ) (f : Fin n → ℝ) (w : FullBiasRankSample d n) (j : Fin n) (i : Fin (2+d)) : ℝ :=
  let U := scalarFactorOLSResidual (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w) (signVector w.2)
  U j i-f j*g i

def fullBiasProtectedRows (d : ℕ) : Fin 2 ↪ Fin (2+d) :=
  ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

def fullBiasSelectedSofarProtectedResiduals {d n : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    (g : Fin (2+d) → ℝ) (f : Fin n → ℝ) (w : FullBiasRankSample d n) (j : Fin n) (i : Fin 2) : ℝ :=
  fullBiasSelectedSofarPanelResiduals m A g f w j (fullBiasProtectedRows d i)

def fullBiasSelectedSofarFailure {d n : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    (g : FullBiasRankSample d n → Fin (2+d) → ℝ) : Set (FullBiasRankSample d n) :=
  {w | (∃ j : ℕ, dccEdgeIterations (scalarFactorOLSResidual
    (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w) (signVector w.2)) 2 (j+1) ≠ some 1) ∨ g w = 0}

set_option maxHeartbeats 1100000 in
/-- A late-date error bound for the actual extracted residual block on
the same full sample as the rank selector. Correlation parameters may
come from any full-dimensional fit on the legally allowed simplex. -/
theorem fullBiasSelectedSofar_late_residual_risk
    (d m : ℕ → ℕ) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
        ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDims : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 6 ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    (fit : BiasMarginalFit) (hFit : ∀ i n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun j => z j.val)) z n ≤ marginalQmlLoss θ z n)
    (C a b : ∀ n, FullBiasRankSample (d n) n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1) :
    let x (n : ℕ) (w : FullBiasRankSample (d n) n) :=
      fullBiasSelectedSofarProtectedResiduals (m n) (A n) (g n w) (f n w) w
    ∃ K : ℕ, ∃ p > (0 : ℝ), ∀ᶠ n in atTop, ∃ t : ℕ, n+1-K < t ∧ t ≤ n+1 ∧
      p ≤ (fullBiasRankSampleLaw (d n) n).real {w | w ∉ fullBiasSelectedSofarFailure (m n) (A n) (g n) ∧
        (1/16000 : ℝ) ≤ ‖(extractedResidualBlockWithCoefficients (extractedResidualMarginalParameters fit (x n w))
          (x n w) (C n w) (rate n) (a n w) (b n w)).covariance t-biasVaryingCovariance t w.1.1.1‖} := by
  intro x
  let Ω (n : ℕ) := FullBiasRankSample (d n) n
  let μ (n : ℕ) := fullBiasRankSampleLaw (d n) n
  let path (n : ℕ) (w : Ω n) := w.1.1.1
  let ε (n : ℕ) (w : Ω n) := protectedResidualMaxError (x n w) (path n w)
  let skip (n : ℕ) := fullBiasSelectedSofarFailure (m n) (A n) (g n)
  have hLaw (n : ℕ) : MeasurePreserving (path n) (μ n) biasPathLaw := fullBiasRankSampleLaw_protectedPath _ _
  have hTail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => (μ n).real (skip n ∪ {w | δ ≤ ε n w})) atTop (𝓝 0) := by
    have hD : Tendsto (fun n : ℕ => (d n+2 : ℝ)^2*fullBiasSampleGramConstant/(n : ℝ)) atTop (𝓝 0) := by
      have hh : Tendsto (fun n : ℕ => fullBiasSampleGramConstant*((d n+2 : ℝ)^2/(n : ℝ))) atTop (𝓝 0) :=
        by simpa only [mul_zero] using hOrder.const_mul fullBiasSampleGramConstant
      convert hh using 1
      funext n
      ring
    have hT := tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)
    have hE : Tendsto (fun n : ℕ => 2*(3/2 : ℝ)^2/((n : ℝ)*δ^2)) atTop (𝓝 0) := by
      simpa only [div_div, zero_div] using (tendsto_const_div_atTop_nhds_zero_nat (2*(3/2 : ℝ)^2)).div_const (δ^2)
    have hSum := (hD.add hT).add hE
    simp only [add_zero] at hSum
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hSum
    filter_upwards [hDims] with n hn
    obtain ⟨hDim,hT₀,hm,hmd,hEn⟩ := hn
    have hh := fullBiasSelectedSofar_failure_tail hDim hT₀ hm hmd hEn (A n) (g n) (f n) (hMin n) hδ
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hh
    intro w hw
    change w ∈ skip n ∨ δ ≤ ε n w at hw
    rcases hw with hs | he
    · exact hs.elim Or.inl fun h => Or.inr (Or.inl h)
    · obtain ⟨i,j,hij⟩ := protectedResidualMaxError_leading_event (x n w) (path n w) hδ he
      exact Or.inr (Or.inr ⟨i,j,hij⟩)
  have hErr (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n => (μ n).real {w | δ ≤ ε n w}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono Set.subset_union_right (measure_ne_top _ _)) (hTail δ hδ)
  have hSkip : Tendsto (fun n => (μ n).real (skip n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono Set.subset_union_left (measure_ne_top _ _)) (hTail 1 (by norm_num))
  exact biasExtractedOpenResidual_late_risk_varying μ path hLaw fit hFit x ε
    (fun n w => protectedResidualMaxError_nonneg (x n w) (path n w))
    (fun n w j i => protectedResidual_abs_error_le_max (x n w) (path n w) j i)
    hErr C a b rate hC hr hRate hAB skip hSkip

/-- Fitting all marginal paths and forming the full thresholded DCC block
commutes with restricting to the protected coordinates at fixed a and b. -/
theorem extractedResidualBlockWithCoefficients_submatrix {d k n : ℕ}
    (θ : Fin d → MarginalQmlParam) (x : Fin n → Fin d → ℝ) (E : Fin k ↪ Fin d)
    (c rate a b : ℝ) (t : ℕ) :
    ((extractedResidualBlockWithCoefficients θ x c rate a b).covariance t).submatrix E E =
      (extractedResidualBlockWithCoefficients (θ ∘ E) (fun j => x j ∘ E) c rate a b).covariance t := by
  let g := initializedResidualGarchInput θ (finiteResidualPairPath x)
  have hg : g.onCoordinates E = initializedResidualGarchInput (θ ∘ E)
      (finiteResidualPairPath (fun j => x j ∘ E)) := by
    have hf (t : ℤ) (i : Fin k) : finiteResidualPairPath x t (E i) =
        finiteResidualPairPath (fun j => x j ∘ E) t i := by
      by_cases ht : 0 < t ∧ t ≤ (n : ℤ) <;> simp [finiteResidualPairPath,ht]
    simp only [g,MarginalGarchInputs.onCoordinates,initializedResidualGarchInput,Function.comp_def,hf]
  have h := dccBlockFromGarch_residual_covariance_submatrix g E a b c rate 1 n t
  rw [hg, Matrix.submatrix_one_embedding] at h
  exact h

set_option maxHeartbeats 850000 in
/-- The error bound applies to the principal block of the full fitted
residual covariance in step 4b with all marginal fits and all off-diagonal
target entries computed from the same data. -/
theorem fullBiasSelectedSofar_late_full_residual_principal_risk
    (d m : ℕ → ℕ) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
        ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDims : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 6 ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n i (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit n i (fun j => z j.val)) z n ≤ marginalQmlLoss θ z n)
    (C a b : ∀ n, FullBiasRankSample (d n) n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1) :
    let x (n : ℕ) (w : FullBiasRankSample (d n) n) :=
      fullBiasSelectedSofarPanelResiduals (m n) (A n) (g n w) (f n w) w
    let θ (n : ℕ) (w : FullBiasRankSample (d n) n) (i : Fin (2+d n)) := fit n i (fun j => x n w j i)
    ∃ K : ℕ, ∃ p > (0 : ℝ), ∀ᶠ n in atTop, ∃ t : ℕ, n+1-K < t ∧ t ≤ n+1 ∧
      p ≤ (fullBiasRankSampleLaw (d n) n).real {w | w ∉ fullBiasSelectedSofarFailure (m n) (A n) (g n) ∧
        (1/16000 : ℝ) ≤ ‖((extractedResidualBlockWithCoefficients (θ n w) (x n w)
          (C n w) (rate n) (a n w) (b n w)).covariance t).submatrix (fullBiasProtectedRows (d n))
          (fullBiasProtectedRows (d n))-biasVaryingCovariance t w.1.1.1‖} := by
  intro x θ
  let fitPair : BiasMarginalFit := fun i n => fit n (fullBiasProtectedRows (d n) i)
  have h := fullBiasSelectedSofar_late_residual_risk d m A g f hMin hDims hOrder fitPair
    (fun i n z ψ => hFit n (fullBiasProtectedRows (d n) i) z ψ) C a b rate hC hr hRate hAB
  obtain ⟨K,p,hp,hRisk⟩ := h
  refine ⟨K,p,hp,?_⟩
  filter_upwards [hRisk] with n hn
  obtain ⟨t,ht₀,ht₁,hT⟩ := hn
  refine ⟨t,ht₀,ht₁,hT.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  rintro w ⟨hSel,hErr⟩
  refine ⟨hSel,?_⟩
  rw [extractedResidualBlockWithCoefficients_submatrix]
  exact hErr

/-- The principal forecast error is relative to the actual conditional
covariance under the complete return and observed-factor history. -/
theorem fullBiasSelectedSofar_late_observed_residual_risk
    (d m : ℕ → ℕ) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
        ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDims : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 6 ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n i (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit n i (fun j => z j.val)) z n ≤ marginalQmlLoss θ z n)
    (C a b : ∀ n, FullBiasRankSample (d n) n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1) :
    let x (n : ℕ) (w : FullBiasRankSample (d n) n) :=
      fullBiasSelectedSofarPanelResiduals (m n) (A n) (g n w) (f n w) w
    let θ (n : ℕ) (w : FullBiasRankSample (d n) n) (i : Fin (2+d n)) := fit n i (fun j => x n w j i)
    ∃ K : ℕ, ∃ p > (0 : ℝ), ∀ᶠ n in atTop, ∃ t : ℕ, n+1-K < t ∧ t ≤ n+1 ∧
      p ≤ (fullBiasRankSampleLaw (d n) n).real {w | w ∉ fullBiasSelectedSofarFailure (m n) (A n) (g n) ∧
        (1/16000 : ℝ) ≤ ‖((extractedResidualBlockWithCoefficients (θ n w) (x n w)
          (C n w) (rate n) (a n w) (b n w)).covariance t).submatrix (fullBiasProtectedRows (d n))
          (fullBiasProtectedRows (d n)) - fullBiasRankProtectedConditionalCovariance (A n)
            (fullBiasScaledLatentLoading (d n) (m n)) (t-1) w‖} := by
  intro x θ
  obtain ⟨K,p,hp,hRisk⟩ := fullBiasSelectedSofar_late_full_residual_principal_risk d m A g f hMin
    hDims hOrder fit hFit C a b rate hC hr hRate hAB
  refine ⟨K,p,hp,?_⟩
  filter_upwards [hRisk] with n hn
  obtain ⟨t,ht₀,ht₁,hT⟩ := hn
  let μ := fullBiasRankSampleLaw (d n) n
  let cov := fullBiasRankProtectedConditionalCovariance (T := n) (A n)
    (fullBiasScaledLatentLoading (d n) (m n)) (t-1)
  let E (w : FullBiasRankSample (d n) n) := ((extractedResidualBlockWithCoefficients (θ n w) (x n w)
    (C n w) (rate n) (a n w) (b n w)).covariance t).submatrix (fullBiasProtectedRows (d n))
      (fullBiasProtectedRows (d n))
  let good := (fullBiasSelectedSofarFailure (m n) (A n) (g n))ᶜ
  have hDate : ((↑(t-1 : ℕ) : ℤ)+1) = (t : ℤ) := by
    have ht : 0 < t := by omega
    have he : (t-1)+1 = t := by omega
    exact_mod_cast he
  have hCov : cov =ᵐ[μ] fun w => biasVaryingCovariance (t : ℤ) w.1.1.1 := by
    have h := fullBiasRankProtectedConditionalCovariance_eq (T := n) (A n)
      (fullBiasScaledLatentLoading (d n) (m n)) (t-1) (by omega)
        (fullBiasScaledLatentLoading_protected (d n) (m n))
    rwa [hDate] at h
  have hSets : {w | w ∈ good ∧ (1/16000 : ℝ) ≤ ‖E w-biasVaryingCovariance (t : ℤ) w.1.1.1‖}
      =ᵐ[μ] {w | w ∈ good ∧ (1/16000 : ℝ) ≤ ‖E w-cov w‖} := by
    filter_upwards [hCov] with w hw
    simp only [Set.mem_ofPred_eq,hw]
  have hMeasure := congrArg ENNReal.toReal (measure_congr hSets)
  refine ⟨t,ht₀,ht₁,hT.trans (le_of_eq hMeasure)⟩

end
end PoetFormal.DCC
