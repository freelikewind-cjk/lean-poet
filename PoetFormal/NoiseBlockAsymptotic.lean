import PoetFormal.NoiseBlockSpectrum
import PoetFormal.OuterBlockAsymptotic
import PoetFormal.AlignmentProbability

open MeasureTheory Filter Asymptotics
open scoped Matrix Topology
namespace PoetFormal
noncomputable section

theorem noise_block_failure_dimension_bound {p T N b : ℕ}
    (hp : 0 < p) (hT : 0 < T) (hN : N ≤ T) {M : ℝ} (hM : 0 ≤ M) :
    (N : ℝ) * b ^ 4 * p ^ 2 * M / (max (p : ℝ) T) ^ 4 ≤
      (b : ℝ) ^ 4 * M / min (p : ℝ) T := by
  let d : ℝ := max (p : ℝ) T
  let m : ℝ := min (p : ℝ) T
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hd : 0 < d := lt_max_of_lt_left hpR
  have hm : 0 < m := lt_min hpR hTR
  have hn : (N : ℝ) ≤ d := (by exact_mod_cast hN : (N : ℝ) ≤ T).trans (le_max_right _ _)
  have hp' : (p : ℝ) ≤ d := le_max_left _ _
  have hm' : m ≤ d := (min_le_left _ _).trans hp'
  have hp2 := pow_le_pow_left₀ hpR.le hp' 2
  have hprod := mul_le_mul (mul_le_mul hn hp2 (sq_nonneg _) hd.le) hm'
    hm.le (mul_nonneg hd.le (sq_nonneg d))
  have hprod' : (N : ℝ) * p ^ 2 * m ≤ d ^ 4 := by nlinarith only [hprod]
  have hscaled := mul_le_mul_of_nonneg_left hprod' (show 0 ≤ (b : ℝ) ^ 4 * M by positivity)
  apply (div_le_div_iff₀ (pow_pos hd 4) hm).mpr
  nlinarith only [hscaled]

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

omit [IsProbabilityMeasure μ] in
theorem fluctuation_budget_nonneg (G : FixedFactorSource Ω E μ p T K S) : 0 ≤ S.M :=
  (integral_nonneg fun ω => by positivity).trans
    (G.fluctuation_moment (⟨0,G.hT⟩ : Fin T) ⟨0,G.hT⟩)

theorem noise_blocks_norm_max_dimension_tail (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (times : Fin N → Fin b → Fin T) (htimes : ∀ k, Function.Injective (times k))
    (hN : N ≤ T) :
    μ.real {ω | ∃ k, (S.temporal + 1) * max (p : ℝ) T <
      ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ)
        ((noiseBlock (G.residuals ω) (times k))ᵀ * noiseBlock (G.residuals ω) (times k))‖} ≤
      (b : ℝ) ^ 4 * S.M / min (p : ℝ) T := by
  have hL : 0 ≤ S.temporal := tsum_nonneg fun k => Mixing.covarianceEnvelope_nonneg _ _ _ k
  have hcut : (p : ℝ) * S.temporal + max (p : ℝ) T ≤ (S.temporal + 1) * max (p : ℝ) T := by
    nlinarith only [mul_le_mul_of_nonneg_right (le_max_left (p : ℝ) T) hL]
  apply (measureReal_mono (μ := μ) (s₂ := {ω | ∃ k, (p : ℝ) * S.temporal + max (p : ℝ) T <
    ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ)
      ((noiseBlock (G.residuals ω) (times k))ᵀ * noiseBlock (G.residuals ω) (times k))‖}) ?_).trans
    ((G.noise_blocks_norm_source_tail times htimes (lt_max_of_lt_left (by exact_mod_cast G.hp))).trans
      (noise_block_failure_dimension_bound G.hp G.hT hN G.fluctuation_budget_nonneg))
  rintro ω ⟨k,hk⟩
  exact ⟨k,hcut.trans_lt hk⟩

end FixedFactorSource

/-- Any fixed logarithmic power can be used as a block length without losing the fourth-moment gate. -/
theorem logarithmic_block_fourth_gate {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) :
    Tendsto (fun n => (outerLogBlock r L (1 + Real.log (m n)) : ℝ) ^ 4 / (m n : ℝ)) atTop (𝓝 0) := by
  have hy : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n => (m n : ℝ) ^ (r / 16)) := by
    have ht : Tendsto (fun n => (m n : ℝ) ^ (r / 16)) atTop atTop :=
      (tendsto_rpow_atTop (show 0 < r / 16 by positivity)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)
    exact (isLittleO_one_left_iff ℝ).mpr (tendsto_norm_atTop_atTop.comp ht)
  have hgate := outerLogBlock_gate_eventually (m := 4) hm hr hL (by norm_num)
    (show 0 < r / 16 by positivity) (show 2 * 4 * (r / 16) < r by linarith)
    hy (Eventually.of_forall fun _ => le_rfl)
  have hzero : Tendsto (fun n => 1 / Real.sqrt (m n : ℝ)) atTop (𝓝 0) := inverse_sqrt_tendsto_zero hm
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hzero
  filter_upwards [hgate, hm.eventually_ge_atTop 1] with n hg hn
  have hnR : (0 : ℝ) < m n := by exact_mod_cast (show 0 < m n by omega)
  have hh : (outerLogBlock r L (1 + Real.log (m n)) : ℝ) ^ 4 ≤ Real.sqrt (m n) := by
    norm_num only [Real.rpow_ofNat] at hg
    linarith [pow_nonneg (Nat.cast_nonneg (outerLogBlock r L (1 + Real.log (m n))) : (0 : ℝ) ≤ _) 4]
  apply (div_le_div_of_nonneg_right hh hnR.le).trans_eq
  have hs := Real.sq_sqrt hnR.le
  field_simp
  nlinarith

namespace FixedFactorSource

/-- The actual source-model block norms pass the logarithmic-length cutoff with probability
tending to one. The blocks need not be independent, disjoint, or consecutive. -/
theorem logarithmic_noise_blocks_tail_tendsto
    {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p T N : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (times : ∀ n, Fin (N n) →
      Fin (outerLogBlock r L (1 + Real.log ((min (p n) (T n) : ℕ) : ℝ))) → Fin (T n))
    (htimes : ∀ n k, Function.Injective (times n k)) (hN : ∀ n, N n ≤ T n) :
    Tendsto (fun n => (μ n).real {ω | ∃ k, (S.temporal + 1) * max (p n : ℝ) (T n) <
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (outerLogBlock r L
        (1 + Real.log ((min (p n) (T n) : ℕ) : ℝ))))
        ((noiseBlock ((G n).residuals ω) (times n k))ᵀ *
          noiseBlock ((G n).residuals ω) (times n k))‖}) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => min (p n) (T n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hp.eventually_ge_atTop b, hT.eventually_ge_atTop b] with n hn ht
    exact le_min hn ht
  have hz := (logarithmic_block_fourth_gate hm hr hL).mul_const S.M
  have hz' : Tendsto (fun n =>
      (outerLogBlock r L (1 + Real.log ((min (p n) (T n) : ℕ) : ℝ)) : ℝ) ^ 4 * S.M /
        min (p n : ℝ) (T n)) atTop (𝓝 0) := by
    simpa only [Nat.cast_min, div_mul_eq_mul_div, zero_mul] using hz
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hz'
  exact Eventually.of_forall fun n => (G n).noise_blocks_norm_max_dimension_tail
    (times n) (htimes n) (hN n)

end FixedFactorSource
end
end PoetFormal
