import PoetFormal.DCCAuxQmlPath
import PoetFormal.DCCExtractedResidualRefit

/-! Unit-variance consistency for the initialized input of an arbitrary
finite generated panel coupled to the full DCC path. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace PoetFormal.DCC

noncomputable section

def initializedFittedPanelGarchInput {p n : ℕ} (x : Fin n → Fin p → ℝ)
    (fit : Fin p → (Fin n → ℝ) → MarginalQmlParam) : MarginalGarchInputs p 1 1 :=
  initializedResidualGarchInput (fun row => fit row (fun j => x j row)) (finiteResidualPairPath x)

theorem finiteResidualPairPath_date {p n : ℕ} (x : Fin n → Fin p → ℝ) (k : ℕ) (hk : k < n) :
    finiteResidualPairPath x ((k : ℤ)+1) = x ⟨k,hk⟩ := by
  have h : (0 : ℤ) < (k : ℤ)+1 ∧ (k : ℤ)+1 ≤ (n : ℤ) := by omega
  simp [finiteResidualPairPath,h]

theorem initializedFittedPanelGarchInput_variance {p n : ℕ} (x : Fin n → Fin p → ℝ)
    (fit : Fin p → (Fin n → ℝ) → MarginalQmlParam) (row : Fin p) (k : ℕ) :
    (initializedFittedPanelGarchInput x fit).variance ((k : ℤ)+1) row =
      marginalQmlVariance (fit row (fun j => x j row)) (fun t => finiteResidualPairPath x ((t : ℤ)+1) row) k := by
  simp [initializedFittedPanelGarchInput,initializedResidualGarchInput,show (0 : ℤ) < (k : ℤ)+1 by omega]

theorem initializedFittedPanelGarchInput_shock {p n : ℕ} (x : Fin n → Fin p → ℝ)
    (fit : Fin p → (Fin n → ℝ) → MarginalQmlParam) (row : Fin p) (k : ℕ) (hk : k < n) :
    let G := initializedFittedPanelGarchInput x fit
    standardizedMarginalShock G ((k : ℤ)+1) row = x ⟨k,hk⟩ row/Real.sqrt (G.variance ((k : ℤ)+1) row) := by
  intro G
  change (if 0 < (k : ℤ)+1 then finiteResidualPairPath _ ((k : ℤ)+1) row else 0)/_ = _
  rw [ite_eq_left (show (0 : ℤ) < (k : ℤ)+1 by omega),finiteResidualPairPath_date x k hk]
  rfl

/-- A common variance floor controls standardized shocks via the two
separate errors of the extracted residual and the variance estimate. -/
theorem auxQml_standardizedShock_error {x y v R : ℝ} (hx : |x| ≤ R) (hv : (1/4 : ℝ) ≤ v) :
    |y/Real.sqrt v-x| ≤ 2*|y-x|+4*R*|v-1| := by
  have hQ : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hS : (1/2 : ℝ) ≤ Real.sqrt v := hQ ▸ Real.sqrt_le_sqrt hv
  have hInv : |(Real.sqrt v)⁻¹-1| ≤ 4*|v-1| := by
    have h := sqrt_inv_sub_abs_le (by norm_num : (0 : ℝ) < 1/4) hv (by norm_num : (1/4 : ℝ) ≤ 1)
    rw [hQ,Real.sqrt_one,inv_one,show (2 : ℝ)*(1/2)^3=1/4 by norm_num] at h
    exact h.trans_eq (by ring)
  have hD : |(y-x)/Real.sqrt v| ≤ 2*|y-x| := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0 : ℝ) < 1/2) hS).trans_eq (by ring)
  rw [show y/Real.sqrt v-x = (y-x)/Real.sqrt v+x*((Real.sqrt v)⁻¹-1) by
    simp only [div_eq_mul_inv]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hX := mul_le_mul hx hInv (abs_nonneg _) ((abs_nonneg _).trans hx)
  linarith only [hD,hX]

/-- Uniform errors on a full generated panel, for its selected auxiliary
coordinate, up to the final one-step variance prediction. -/
theorem fullBiasAuxQml_panel_tendsto_of_unit_comparison
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (d : ℕ → ℕ) (i : ∀ n, Fin (d n)) (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hLaw : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n)))
    (panel : ∀ n, Ω n → Fin n → Fin (2+d n) → ℝ)
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n row (z : ℕ → ℝ),
      marginalQmlLoss (fit n row (fun j => z j.val)) z n ≤ marginalQmlLoss auxUnitQmlParam z n)
    (hData : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w | ∃ j : Fin n, e ≤
      |panel n w j (finSumFinEquiv (Sum.inr (i n)))-fullBiasAuxSampleShock (i n) j.val (path n w)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let G n (w : Ω n) := initializedFittedPanelGarchInput (panel n w) (fit n)
    let row n : Fin (2+d n) := finSumFinEquiv (Sum.inr (i n))
    Tendsto (fun n => (μ n).real {w | ∃ k ≤ n, ε ≤ |(G n w).variance ((k : ℤ)+1) (row n)-1|}) atTop (𝓝 0) ∧
    Tendsto (fun n => (μ n).real {w | ∃ k < n, ε ≤ |standardizedMarginalShock (G n w) ((k : ℤ)+1) (row n)-
      fullBiasAuxSampleShock (i n) k (path n w)|}) atTop (𝓝 0) := by
  intro G row
  let x n k (w : Ω n) := fullBiasAuxSampleShock (i n) k (path n w)
  let y n (k : ℕ) (w : Ω n) := finiteResidualPairPath (panel n w) ((k : ℤ)+1) (row n)
  let est n (w : Ω n) := fit n (row n) (fun j => panel n w j (row n))
  have hY (e : ℝ) (he : 0 < e) : Tendsto (fun n => (μ n).real {w | ∃ k < n, e ≤ |y n k w-x n k w|}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (hData e he)
    refine .of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨k,hk,h⟩
    exact ⟨⟨k,hk⟩,by simpa only [y,finiteResidualPairPath_date (panel n w) k hk] using h⟩
  have hE (n : ℕ) (w : Ω n) :
      marginalQmlLoss (est n w) (fun j => y n j w) n ≤ marginalQmlLoss auxUnitQmlParam (fun j => y n j w) n := by
    have hh := hFit n (row n) (fun j => y n j w)
    have hSample : (fun j : Fin n => y n j.val w) = fun j : Fin n => panel n w j (row n) := by
      funext j
      exact congrFun (finiteResidualPairPath_date (panel n w) j.val j.isLt) (row n)
    rw [hSample] at hh
    exact hh
  have hVar (e : ℝ) (he : 0 < e) : Tendsto (fun n => (μ n).real {w | ∃ k ≤ n,
      e ≤ |(G n w).variance ((k : ℤ)+1) (row n)-1|}) atTop (𝓝 0) := by
    have h := fullBiasAuxQml_fitted_variance_tendsto_under_map μ d i path hLaw y id
      (fun δ hδ => by simpa only [id_eq,max_self] using hY δ hδ) est hE he
    simpa only [G,initializedFittedPanelGarchInput_variance,est,y,id_eq] using h
  refine ⟨hVar ε hε,?_⟩
  let L := 3+4*fullBiasShockRadius
  have hr := fullBiasShockRadius_nonneg
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := ε/L
  have hδ : 0 < δ := div_pos hε hL
  have hδL : δ*L = ε := div_mul_cancel₀ ε hL.ne'
  let V n := {w : Ω n | ∃ k ≤ n, δ ≤ |(G n w).variance ((k : ℤ)+1) (row n)-1|}
  let E n := {w : Ω n | ∃ j : Fin n, δ ≤ |panel n w j (row n)-x n j.val w|}
  have hU : Tendsto (fun n => (μ n).real (V n)+(μ n).real (E n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hVar δ hδ).add (hData δ hδ)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall fun n =>
    (measureReal_mono (s₂ := V n ∪ E n) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)) hU
  rintro w ⟨k,hk,hBad⟩
  by_contra hOut
  let v := (G n w).variance ((k : ℤ)+1) (row n)
  have hv : (1/4 : ℝ) ≤ v := by
    dsimp only [v,G]
    rw [initializedFittedPanelGarchInput_variance]
    apply marginalQmlVariance_floor
  have hV : |v-1| ≤ δ := (lt_of_not_ge (fun h => hOut (Or.inl ⟨k,hk.le,h⟩))).le
  have hZ : |panel n w ⟨k,hk⟩ (row n)-x n k w| ≤ δ := (lt_of_not_ge (fun h => hOut (Or.inr ⟨⟨k,hk⟩,h⟩))).le
  have hX : |x n k w| ≤ fullBiasShockRadius := fullBiasCompactShock_abs_le _ _
  have hP := auxQml_standardizedShock_error (y := panel n w ⟨k,hk⟩ (row n)) hX hv
  have hh := add_le_add (mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hV (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr))
  change ε ≤ |standardizedMarginalShock (initializedFittedPanelGarchInput _ _) _ _-x n k w| at hBad
  rw [initializedFittedPanelGarchInput_shock _ _ _ k hk] at hBad
  change ε ≤ |panel n w ⟨k,hk⟩ (row n)/Real.sqrt v-x n k w| at hBad
  dsimp only [L] at hδL
  nlinarith only [hBad,hP,hh,hδL,hδ]

/-- Global minimization on the original parameter box implies the required comparison. -/
theorem fullBiasAuxQml_panel_variance_and_shock_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (d : ℕ → ℕ) (i : ∀ n, Fin (d n)) (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hLaw : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n)))
    (panel : ∀ n, Ω n → Fin n → Fin (2+d n) → ℝ)
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n row (z : ℕ → ℝ) ψ, marginalQmlLoss (fit n row (fun j => z j.val)) z n ≤ marginalQmlLoss ψ z n)
    (hData : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w | ∃ j : Fin n, e ≤
      |panel n w j (finSumFinEquiv (Sum.inr (i n)))-fullBiasAuxSampleShock (i n) j.val (path n w)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let G n (w : Ω n) := initializedFittedPanelGarchInput (panel n w) (fit n)
    let row n : Fin (2+d n) := finSumFinEquiv (Sum.inr (i n))
    Tendsto (fun n => (μ n).real {w | ∃ k ≤ n, ε ≤ |(G n w).variance ((k : ℤ)+1) (row n)-1|}) atTop (𝓝 0) ∧
    Tendsto (fun n => (μ n).real {w | ∃ k < n, ε ≤ |standardizedMarginalShock (G n w) ((k : ℤ)+1) (row n)-
      fullBiasAuxSampleShock (i n) k (path n w)|}) atTop (𝓝 0) :=
  fullBiasAuxQml_panel_tendsto_of_unit_comparison μ d i path hLaw panel fit
    (fun n row z => hFit n row z auxUnitQmlParam) hData hε

end
end PoetFormal.DCC
