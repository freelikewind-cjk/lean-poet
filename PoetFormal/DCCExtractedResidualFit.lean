import PoetFormal.DCCResidualMarginalPerturbation

/-! The actual finite-sample marginal minimizer remains consistent when
factor extraction changes the residual data by a vanishing error. -/

open MeasureTheory Filter
open scoped Topology

namespace PoetFormal.DCC

noncomputable section

private theorem biasResidual_abs_le_three_halves (i : Fin 2) (ω : SeedPath 3) (t : ℤ) :
    |biasVaryingReturn t ω i| ≤ 3/2 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact (biasVaryingReturn_sq_le_two i ω t).trans (by norm_num)

/-- The residual input may depend arbitrarily on the same sample. Its
maximum error over the observed periods, measured in probability, suffices. -/
theorem biasExtractedResidualMarginalFit_tendsto_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw) (i : Fin 2)
    (x : ℕ → Ω → ℕ → ℝ) (ε : ℕ → Ω → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω)
    (hxy : ∀ n ω (k : ℕ), k < n →
      |x n ω k-biasVaryingReturn ((k : ℤ)+1) (path ω) i| ≤ ε n ω)
    (hErr : TendstoInMeasure μ ε atTop (fun _ => 0))
    (fit : ∀ n : ℕ, (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n) :
    TendstoInMeasure μ (fun n ω => fit n (fun k => x n ω k.val)) atTop
      (fun _ => trueMarginalQmlParam) := by
  let θhat (n : ℕ) (ω : Ω) := fit n (fun k => x n ω k.val)
  let y (ω : Ω) (k : ℕ) := biasVaryingReturn ((k : ℤ)+1) (path ω) i
  let gap (n : ℕ) (ω : Ω) :=
    marginalQmlLoss (θhat n ω) (y ω) n-marginalQmlLoss trueMarginalQmlParam (y ω) n
  let err (n : ℕ) (ω : Ω) := if ε n ω ≤ 1/2 then 176*ε n ω else gap n ω
  refine biasMarginalQmlApproximateEstimator_tendsto_under_map μ path hLaw i θhat err ?_ ?_
    (biasMarginalQmlStationaryAverage_tendsto i)
  · intro n ω
    change marginalQmlLoss (θhat n ω) (y ω) n ≤
      marginalQmlLoss trueMarginalQmlParam (y ω) n+err n ω
    by_cases h : ε n ω ≤ 1/2
    · rw [show err n ω = 176*ε n ω from ite_eq_left h]
      have hy (k : ℕ) : |y ω k| ≤ 3/2 := biasResidual_abs_le_three_halves i (path ω) _
      have hx (k : ℕ) (hk : k < n) : |x n ω k| ≤ 2 := by
        have hTri := abs_sub_le (x n ω k) (y ω k) 0
        rw [sub_zero,sub_zero] at hTri
        linarith only [hTri,hy k,hxy n ω k hk,h]
      exact marginalQmlMinimizer_true_loss_error (hε n ω) hx
        (fun k _ => (hy k).trans (by norm_num))
        (fun k _ => biasVaryingReturn_sq_le_two i (path ω) _) (hxy n ω)
        (θhat n ω) trueMarginalQmlParam (hFit n (x n ω) _)
    · rw [show err n ω = gap n ω from ite_eq_right h]
      unfold gap
      linarith
  · refine tendstoInMeasure_iff_measureReal_norm.mpr fun r hr => ?_
    let s := min (1/2 : ℝ) (r/176)
    have hs : 0 < s := lt_min (by norm_num) (by positivity)
    have hTail := tendstoInMeasure_iff_measureReal_norm.mp hErr s hs
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)) hTail
    intro ω hω
    change r ≤ ‖err n ω-0‖ at hω
    change s ≤ ‖ε n ω-0‖
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg (hε n ω)]
    by_contra! hsmall
    have hHalf : ε n ω ≤ 1/2 := hsmall.le.trans (min_le_left _ _)
    have hs' : 0 ≤ 176*ε n ω := mul_nonneg (by norm_num) (hε n ω)
    rw [sub_zero,show err n ω = 176*ε n ω from ite_eq_left hHalf,Real.norm_eq_abs,abs_of_nonneg hs'] at hω
    have hlt : ε n ω < r/176 := hsmall.trans_le (min_le_right _ _)
    linarith only [hω,hlt]

theorem biasExtractedResidualMarginalFit_tendsto (i : Fin 2)
    (x : ℕ → SeedPath 3 → ℕ → ℝ) (ε : ℕ → SeedPath 3 → ℝ)
    (hε : ∀ n ω, 0 ≤ ε n ω)
    (hxy : ∀ n ω (k : ℕ), k < n →
      |x n ω k-biasVaryingReturn ((k : ℤ)+1) ω i| ≤ ε n ω)
    (hErr : TendstoInMeasure biasPathLaw ε atTop (fun _ => 0))
    (fit : ∀ n : ℕ, (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n (z : ℕ → ℝ) θ,
      marginalQmlLoss (fit n (fun k => z k.val)) z n ≤ marginalQmlLoss θ z n) :
    TendstoInMeasure biasPathLaw (fun n ω => fit n (fun k => x n ω k.val)) atTop
      (fun _ => trueMarginalQmlParam) :=
  biasExtractedResidualMarginalFit_tendsto_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) i x ε hε hxy hErr fit hFit

end
end PoetFormal.DCC
