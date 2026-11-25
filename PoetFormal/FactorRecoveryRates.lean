import PoetFormal.FactorUniformSource
import PoetFormal.Consistency

/-! # Probability-rate interfaces for fixed-K factor recovery

Tuning constants may depend on the requested failure probability, but not
on the row of the triangular array. Probability spaces may vary by row.
-/

open MeasureTheory Filter
open scoped BigOperators Topology
namespace PoetFormal
noncomputable section

theorem observation_times_nonempty {T : ℕ} (hT : 0 < T) :
    (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩

def pcaFactorCoordinateMeanError {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (k : Fin K) : ℝ :=
  (∑ t, (pcaFactorErrorRow B F U hK t k) ^ 2) / (T : ℝ)

theorem pcaFactorCoordinateMeanError_nonneg {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (k : Fin K) : 0 ≤ pcaFactorCoordinateMeanError B F U hK k := by
  unfold pcaFactorCoordinateMeanError
  positivity

theorem pcaFactorCoordinateMeanError_le {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (k : Fin K) : pcaFactorCoordinateMeanError B F U hK k ≤ pcaFactorMeanError B F U hK := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  apply Finset.sum_le_sum
  intro t _
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)

def pcaFactorMaxCoordinateMeanError {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hK0 : 0 < K) : ℝ :=
  Finset.univ.sup' (observation_times_nonempty hK0) (pcaFactorCoordinateMeanError B F U hK)

theorem pcaFactorMaxCoordinateMeanError_bounds {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hK0 : 0 < K) :
    0 ≤ pcaFactorMaxCoordinateMeanError B F U hK hK0 ∧
      pcaFactorMaxCoordinateMeanError B F U hK hK0 ≤ pcaFactorMeanError B F U hK := by
  constructor
  · exact (pcaFactorCoordinateMeanError_nonneg B F U hK ⟨0, hK0⟩).trans
      (Finset.le_sup' (pcaFactorCoordinateMeanError B F U hK) (Finset.mem_univ _))
  · exact Finset.sup'_le _ _ (fun k _ => pcaFactorCoordinateMeanError_le B F U hK k)

def pcaFactorMaxError {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) : ℝ :=
  Finset.univ.sup' (observation_times_nonempty hT) (fun t => ‖pcaFactorErrorRow B F U hK t‖)

theorem pcaFactorMaxError_nonneg {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) : 0 ≤ pcaFactorMaxError B F U hK hT := by
  unfold pcaFactorMaxError
  exact (norm_nonneg (pcaFactorErrorRow B F U hK ⟨0, hT⟩)).trans
    (Finset.le_sup' (fun t : Fin T => ‖pcaFactorErrorRow B F U hK t‖)
      (Finset.mem_univ (⟨0, hT⟩ : Fin T)))

theorem lt_pcaFactorMaxError_iff {p T K : ℕ} (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Matrix (Fin T) (Fin K) ℝ) (U : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) (v : ℝ) :
    v < pcaFactorMaxError B F U hK hT ↔ ∃ t, v < ‖pcaFactorErrorRow B F U hK t‖ := by
  have h := Finset.lt_sup'_iff (s := (Finset.univ : Finset (Fin T)))
    (observation_times_nonempty hT)
    (a := v) (f := fun t : Fin T => ‖pcaFactorErrorRow B F U hK t‖)
  change (v < Finset.univ.sup' (observation_times_nonempty hT)
    (fun t : Fin T => ‖pcaFactorErrorRow B F U hK t‖)) ↔ _
  simpa only [Finset.mem_univ, true_and] using h

def factorMeanRate (p T : ℕ) : ℝ := 1 / (T : ℝ) + 1 / (p : ℝ)
def factorUniformRate (p T : ℕ) : ℝ := Real.sqrt (1 / (T : ℝ)) + Real.sqrt (Real.sqrt T / (p : ℝ))

theorem inverse_square_budget_exists (D ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ D / s ^ 2 ≤ ε := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun n : ℕ => D / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero]
      using (hi.pow 2).const_mul D
  obtain ⟨n, hn, hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and (ht.eventually_le_const hε)).exists
  exact ⟨n, by exact_mod_cast hn, hb⟩

theorem isBigOInProbability_of_tunable_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (rate vanish : ℕ → ℝ)
    (hvanish : Tendsto vanish atTop (𝓝 0))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ n in atTop, (μ n).real {ω | A * rate n < |X n ω|} ≤ vanish n + ε) :
    IsBigOInProbability μ X rate := by
  intro δ hδ
  obtain ⟨A, hA, ht⟩ := htail (δ / 2) (by positivity)
  refine ⟨A, hA, ?_⟩
  filter_upwards [ht, hvanish.eventually_le_const (show 0 < δ / 2 by positivity)] with n hn hv
  linarith

theorem factor_mean_radius_le (p T K : ℕ) (L s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
    4 / d ^ 2 * ((K : ℝ) * L ^ 2 / T + (K : ℝ) * s / p + 2 * ((K : ℝ) * (s * s) / p)) ≤
      (4 / d ^ 2 * ((K : ℝ) * L ^ 2 + (K : ℝ) * s + 2 * (K : ℝ) * s ^ 2) + 1) *
        factorMeanRate p T := by
  have h1 : 0 ≤ (K : ℝ) * L ^ 2 / (p : ℝ) := by positivity
  have h2 : 0 ≤ (K : ℝ) * s / (T : ℝ) := by positivity
  have h3 : 0 ≤ 2 * (K : ℝ) * s ^ 2 / (T : ℝ) := by positivity
  have h4 : 0 ≤ 4 / d ^ 2 := by positivity
  have h5 : 0 ≤ 1 / (T : ℝ) + 1 / (p : ℝ) := by positivity
  unfold factorMeanRate
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 ⊢
  nlinarith [mul_nonneg h4 h1, mul_nonneg h4 h2, mul_nonneg h4 h3]

theorem factor_uniform_radius_le (p T K : ℕ) (L s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
    (1 / d) * (Real.sqrt ((K : ℝ) * L ^ 2 / T) +
      Real.sqrt ((K : ℝ) * (s * Real.sqrt T / (p : ℝ))) +
      Real.sqrt ((K : ℝ) * (s * s * Real.sqrt T) / (p : ℝ)) +
      Real.sqrt ((K : ℝ) * (s * s * Real.sqrt T) / (p : ℝ))) ≤
      ((1 / d) * (Real.sqrt ((K : ℝ) * L ^ 2) + Real.sqrt ((K : ℝ) * s) +
        2 * Real.sqrt ((K : ℝ) * s ^ 2)) + 1) * factorUniformRate p T := by
  have h1 : Real.sqrt ((K : ℝ) * L ^ 2 / T) =
      Real.sqrt ((K : ℝ) * L ^ 2) * Real.sqrt (1 / (T : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have h2 : Real.sqrt ((K : ℝ) * (s * Real.sqrt T / (p : ℝ))) =
      Real.sqrt ((K : ℝ) * s) * Real.sqrt (Real.sqrt T / (p : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have h3 : Real.sqrt ((K : ℝ) * (s * s * Real.sqrt T) / (p : ℝ)) =
      Real.sqrt ((K : ℝ) * s ^ 2) * Real.sqrt (Real.sqrt T / (p : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [h1, h2, h3]
  unfold factorUniformRate
  have hc1 : 0 ≤ (1 / d) * Real.sqrt ((K : ℝ) * L ^ 2) * Real.sqrt (Real.sqrt T / (p : ℝ)) := by positivity
  have hc2 : 0 ≤ (1 / d) * Real.sqrt ((K : ℝ) * s) * Real.sqrt (1 / (T : ℝ)) := by positivity
  have hc3 : 0 ≤ (1 / d) * Real.sqrt ((K : ℝ) * s ^ 2) * Real.sqrt (1 / (T : ℝ)) := by positivity
  nlinarith [Real.sqrt_nonneg (1 / (T : ℝ)), Real.sqrt_nonneg (Real.sqrt T / (p : ℝ))]

end
end PoetFormal
