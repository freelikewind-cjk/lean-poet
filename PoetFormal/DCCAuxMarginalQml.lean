import PoetFormal.DCCAuxQmlIdentification
import PoetFormal.DCCBoundedInnovationAverage

/-! Uniform consistency of the initialized marginal Gaussian quasi-likelihood
under bounded, conditionally unit-variance observations and estimated inputs.
The probability spaces, observations and fitted residuals may vary by row. -/

open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory

namespace PoetFormal.DCC

noncomputable section

variable {Ω : ℕ → Type*} [s : ∀ n, MeasurableSpace (Ω n)]

/-- The score multiplier is known before the squared innovation at the same date. -/
theorem auxQmlVariance_predictable {Ω' : Type*} (F : ℕ → MeasurableSpace Ω')
    (hF : Monotone F) (x : ℕ → Ω' → ℝ)
    (hAdapt : ∀ k, Measurable[F (k+1)] (fun w => (x k w)^2)) (θ : MarginalQmlParam) (k : ℕ) :
    Measurable[F k] (fun w => marginalQmlVariance θ (fun j => x j w) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_const.add (measurable_const.mul (hAdapt k))).add
      (measurable_const.mul (ih.mono (hF (Nat.le_succ k)) le_rfl))

private theorem auxQml_centered_condExp {Ω' : Type*} [u : MeasurableSpace Ω']
    (μ : Measure Ω') [IsProbabilityMeasure μ] (F : MeasurableSpace Ω') (hF : F ≤ u)
    (x : Ω' → ℝ) (hX : Measurable[u] (fun w => (x w)^2))
    {R : ℝ} (hx : ∀ w, |x w| ≤ R) (hSecond : μ[fun w => (x w)^2 | F] =ᵐ[μ] fun _ => (1 : ℝ)) :
    μ[fun w => (x w)^2-1 | F] =ᵐ[μ] fun _ => (0 : ℝ) := by
  have hI : Integrable (fun w => (x w)^2) μ := Integrable.of_bound hX.aestronglyMeasurable (R^2)
    (.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx w) 2)
  have h := condExp_sub hI (integrable_const (1 : ℝ)) F
  rw [condExp_const hF (1 : ℝ)] at h
  filter_upwards [h,hSecond] with w hw hs
  exact hw.trans (by simp only [Pi.sub_apply,hs,sub_self])

/-- A compact parameter net upgrades martingale convergence at each fixed
parameter to a tail bound for the supremum of the empirical centered scores. -/
theorem auxQmlScore_uniform_of_pointwise (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (x : ∀ n, ℕ → Ω n → ℝ) {R : ℝ} (hx : ∀ n k w, |x n k w| ≤ R)
    (hPoint : ∀ (θ : MarginalQmlParam) (e : ℝ), 0 < e →
      Tendsto (fun n => (μ n).real {w | e ≤ |auxQmlScore θ (fun k => x n k w) n|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ∃ θ : MarginalQmlParam,
      ε ≤ |auxQmlScore θ (fun k => x n k w) n|}) atTop (𝓝 0) := by
  classical
  let L := (R^2+1)*16*(6+4*R^2)
  have hL : 0 < L := by dsimp [L]; positivity
  let r := ε/(2*L)
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨S,_,hS,hCover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set MarginalQmlParam)) hr
  let A := hS.toFinset
  let E n (ψ : MarginalQmlParam) := {w : Ω n | ε/2 ≤ |auxQmlScore ψ (fun k => x n k w) n|}
  have hSum : Tendsto (fun n => ∑ ψ ∈ A, (μ n).real (E n ψ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum A (fun ψ _ => hPoint ψ _ (half_pos hε))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hSum
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine (measureReal_mono (s₂ := ⋃ ψ ∈ A, E n ψ) ?_ (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le A _)
  rintro w ⟨θ,hθ⟩
  obtain ⟨ψ,hψ,hNear⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_univ θ))
  have hd : dist θ ψ < ε/(2*L) := hNear
  have hSmall := (lt_div_iff₀ (show 0 < 2*L by positivity)).1 hd
  refine Set.mem_iUnion₂.mpr ⟨ψ,hS.mem_toFinset.mpr hψ,?_⟩
  let U (p : MarginalQmlParam) := auxQmlScore p (fun k => x n k w) n
  have hD := auxQmlScore_parameter_bound θ ψ (fun k => x n k w) hn (fun k _ => hx n k w)
  change |U θ-U ψ| ≤ L*dist θ ψ at hD
  have hTri := abs_add_le (U θ-U ψ) (U ψ)
  rw [sub_add_cancel] at hTri
  change ε ≤ |U θ| at hθ
  change ε/2 ≤ |U ψ|
  nlinarith only [hSmall,hD,hTri,hθ]

/-- Both the sample mean of the squared innovations and the whole family
of predictable QML scores converge under the same conditional moment assumption. -/
theorem auxQml_innovationMean_and_uniformScore (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, ℕ → MeasurableSpace (Ω n)) (hF : ∀ n, Monotone (F n)) (hFm : ∀ n k, F n k ≤ s n)
    (x : ∀ n, ℕ → Ω n → ℝ)
    (hAdapt : ∀ n k, Measurable[F n (k+1)] (fun w => (x n k w)^2))
    (hSecond : ∀ n k, (μ n)[fun w => (x n k w)^2 | F n k] =ᵐ[μ n] fun _ => (1 : ℝ))
    {R : ℝ} (hx : ∀ n k w, |x n k w| ≤ R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ε ≤ |auxQmlAverage n (fun k => (x n k w)^2-1)|}) atTop (𝓝 0) ∧
    Tendsto (fun n => (μ n).real {w | ∃ θ : MarginalQmlParam,
      ε ≤ |auxQmlScore θ (fun k => x n k w) n|}) atTop (𝓝 0) := by
  let Z n k (w : Ω n) := (x n k w)^2-1
  have hZ n k : Measurable[F n (k+1)] (Z n k) := (hAdapt n k).sub_const _
  have hZc n k : (μ n)[Z n k | F n k] =ᵐ[μ n] fun _ => (0 : ℝ) :=
    auxQml_centered_condExp (μ n) (F n k) (hFm n k) (x n k)
      ((hAdapt n k).mono (hFm n (k+1)) le_rfl) (hx n k) (hSecond n k)
  have hB n k (w : Ω n) : |Z n k w| ≤ R^2+1 := auxQmlInnovation_abs (hx n k w)
  constructor
  · have h := boundedInnovation_weightedAverage_tendsto μ F hF hFm Z (fun _ _ _ => (1 : ℝ))
      hZ (fun _ _ => measurable_const) hZc hB (K := 1) (fun _ _ _ => by norm_num) hε
    simpa only [auxQmlAverage,Z,mul_one] using h
  · apply auxQmlScore_uniform_of_pointwise μ x hx _ hε
    intro θ e he
    let W n k (w : Ω n) := (marginalQmlVariance θ (fun j => x n j w) k)⁻¹-1
    exact boundedInnovation_weightedAverage_tendsto μ F hF hFm Z W hZ
      (fun n k => ((auxQmlVariance_predictable (F n) (hF n) (x n) (hAdapt n) θ k).inv).sub_const _)
      hZc hB (fun n k w => auxQml_inverseWeight_abs θ (fun j => x n j w) k) he

/-- The simultaneous upper tail uses outer probability and therefore also
covers nonunique minimizers and arbitrary choices among them. With horizon
`n`, the last index is the one-step forecast after all `n` observations. -/
theorem auxMarginalQml_all_fits_variance_tendsto_of_scores
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (x y : ∀ n, ℕ → Ω n → ℝ) (horizon : ℕ → ℕ) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hx : ∀ n k w, |x n k w| ≤ R)
    (hSpread : Tendsto (fun n => (μ n).real {w |
      auxQmlAverage n (fun k => ((x n k w)^2-1)^2) < c}) atTop (𝓝 0))
    (hMean : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w |
      e ≤ |auxQmlAverage n (fun k => (x n k w)^2-1)|}) atTop (𝓝 0))
    (hScore : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w |
      ∃ θ : MarginalQmlParam, e ≤ |auxQmlScore θ (fun k => x n k w) n|}) atTop (𝓝 0))
    (hResidual : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w |
      ∃ k < max n (horizon n), e ≤ |y n k w-x n k w|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ∃ θ : MarginalQmlParam,
      marginalQmlLoss θ (fun j => y n j w) n ≤ marginalQmlLoss auxUnitQmlParam (fun j => y n j w) n ∧
      ∃ k ≤ horizon n, ε ≤ |marginalQmlVariance θ (fun j => y n j w) k-1|}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hMod⟩ := auxQmlVariance_fit_modulus (R := R+1) (by positivity) hc
  let δ := min 1 (ε^2/(2*C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (sq_pos_of_pos hε) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC := (le_div_iff₀ (show 0 < 2*C by positivity)).mp (min_le_right 1 (ε^2/(2*C)))
  change δ*(2*C) ≤ ε^2 at hδC
  let A n := {w : Ω n | auxQmlAverage n (fun k => ((x n k w)^2-1)^2) < c}
  let B n := {w : Ω n | δ ≤ |auxQmlAverage n (fun k => (x n k w)^2-1)|}
  let D n := {w : Ω n | ∃ θ : MarginalQmlParam, δ ≤ |auxQmlScore θ (fun k => x n k w) n|}
  let E n := {w : Ω n | ∃ k < max n (horizon n), δ ≤ |y n k w-x n k w|}
  have hU : Tendsto (fun n => ((μ n).real (A n)+(μ n).real (B n))+
      ((μ n).real (D n)+(μ n).real (E n))) atTop (𝓝 0) := by
    simpa only [add_zero] using (hSpread.add (hMean δ hδ)).add ((hScore δ hδ).add (hResidual δ hδ))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hU
  have hnlim := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℕ),hnlim (Iio_mem_nhds hδ)] with n hn hn'
  refine (measureReal_mono (s₂ := (A n ∪ B n) ∪ (D n ∪ E n)) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  rintro w ⟨θ,hFit,k,hk,hBad⟩
  by_contra hOut
  have hV : c ≤ auxQmlAverage n (fun j => ((x n j w)^2-1)^2) :=
    le_of_not_gt (fun h => hOut (Or.inl (Or.inl h)))
  have hM : |auxQmlAverage n (fun j => (x n j w)^2-1)| ≤ δ :=
    (lt_of_not_ge (fun h => hOut (Or.inl (Or.inr h)))).le
  have hS : |auxQmlScore θ (fun j => x n j w) n| ≤ δ :=
    (lt_of_not_ge (fun h => hOut (Or.inr (Or.inl ⟨θ,h⟩)))).le
  have hE j (hj : j < max n (horizon n)) : |y n j w-x n j w| ≤ δ :=
    (lt_of_not_ge (fun h => hOut (Or.inr (Or.inr ⟨j,hj,h⟩)))).le
  have hy j (hj : j < max n (horizon n)) : |y n j w| ≤ R+1 := by
    have ht := abs_add_le (y n j w-x n j w) (x n j w)
    rw [sub_add_cancel] at ht
    linarith only [ht,hx n j w,hE j hj,hδ1]
  have hh := hMod n (horizon n) (fun j => x n j w) (fun j => y n j w) θ δ hn hδ.le hδ1
    (le_of_lt hn') (fun j _ => (hx n j w).trans (by linarith))
    (fun j hj => hy j (hj.trans_le (le_max_left _ _)))
    (fun j hj => hy j (hj.trans_le (le_max_right _ _)))
    (fun j hj => (abs_sub_comm _ _).le.trans (hE j (hj.trans_le (le_max_left _ _))))
    hM hV hS hFit k hk
  have hsq := pow_le_pow_left₀ hε.le hBad 2
  rw [sq_abs] at hsq
  nlinarith only [hδC,hsq,hh,sq_pos_of_pos hε]

/-- Boundedness, unit conditional second moment, nondegenerate empirical
variation of squares, and uniform consistency of the generated residuals
imply uniform variance consistency for all sample QML minimizers. -/
theorem auxMarginalQml_all_fits_variance_tendsto
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, ℕ → MeasurableSpace (Ω n)) (hF : ∀ n, Monotone (F n)) (hFm : ∀ n k, F n k ≤ s n)
    (x y : ∀ n, ℕ → Ω n → ℝ) (horizon : ℕ → ℕ) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hAdapt : ∀ n k, Measurable[F n (k+1)] (fun w => (x n k w)^2))
    (hSecond : ∀ n k, (μ n)[fun w => (x n k w)^2 | F n k] =ᵐ[μ n] fun _ => (1 : ℝ))
    (hx : ∀ n k w, |x n k w| ≤ R)
    (hSpread : Tendsto (fun n => (μ n).real {w |
      auxQmlAverage n (fun k => ((x n k w)^2-1)^2) < c}) atTop (𝓝 0))
    (hResidual : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w |
      ∃ k < max n (horizon n), e ≤ |y n k w-x n k w|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ∃ θ : MarginalQmlParam,
      marginalQmlLoss θ (fun j => y n j w) n ≤ marginalQmlLoss auxUnitQmlParam (fun j => y n j w) n ∧
      ∃ k ≤ horizon n, ε ≤ |marginalQmlVariance θ (fun j => y n j w) k-1|}) atTop (𝓝 0) := by
  have hm (e : ℝ) (he : 0 < e) := auxQml_innovationMean_and_uniformScore μ F hF hFm x hAdapt hSecond hx he
  exact auxMarginalQml_all_fits_variance_tendsto_of_scores μ x y horizon hR hc hx hSpread
    (fun e he => (hm e he).1) (fun e he => (hm e he).2) hResidual hε

end
end PoetFormal.DCC
