import PoetFormal.DynamicMatrixFactorGaussianLagMoments
import PoetFormal.UniformEntryProbability

/-! Transfer from reconstructed factors to the paper's lag moments.
The data-dependent loading fit can use all the observations. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

def sampleCoordinateMeanSquare (x : ℕ → ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (x (t+1))^2

theorem sampleCoordinateMeanSquare_nonneg (x : ℕ → ℝ) (T : ℕ) :
    0 ≤ sampleCoordinateMeanSquare x T := by
  unfold sampleCoordinateMeanSquare
  positivity

private theorem shifted_square_sum_le (x : ℕ → ℝ) (lag T : ℕ) :
    (∑ t ∈ Finset.range (T-lag), (x (t+lag+1))^2) ≤
      ∑ t ∈ Finset.range T, (x (t+1))^2 := by
  by_cases ht : lag ≤ T
  · have h := Finset.sum_range_add (fun k => (x (k+1))^2) lag (T-lag)
    rw [Nat.add_sub_of_le ht] at h
    rw [h]
    simp_rw [Nat.add_comm lag _]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hz : T-lag = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge ht)
    simp only [hz, Finset.range_zero, Finset.sum_empty]
    positivity

private theorem sampleLagCross_abs_le (x y : ℕ → ℝ) (T lag : ℕ) :
    |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range (T-lag), x (t+lag+1) * y (t+1)| ≤
      Real.sqrt (sampleCoordinateMeanSquare x T * sampleCoordinateMeanSquare y T) := by
  let S := Finset.range (T-lag)
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq S (fun t => x (t+lag+1)) (fun t => y (t+1))
  have h₂ : (∑ t ∈ S, (y (t+1))^2) ≤ ∑ t ∈ Finset.range T, (y (t+1))^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      (fun _ _ _ => sq_nonneg _)
  have h := h₁.trans (mul_le_mul (shifted_square_sum_le x lag T) h₂
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [mul_pow]
  calc
    _ ≤ ((T : ℝ)⁻¹)^2 * ((∑ t ∈ Finset.range T, (x (t+1))^2) *
      ∑ t ∈ Finset.range T, (y (t+1))^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by unfold sampleCoordinateMeanSquare; ring

/-- A finite-sample bound for the exact common-denominator lag moment.
It uses only the two coordinate energies and the two reconstruction errors. -/
theorem paperLagMoment_reconstruction_error {k : ℕ} (x y : ℕ → Fin k → ℝ)
    (T lag : ℕ) (i j : Fin k) :
    let fx := sampleCoordinateMeanSquare (fun t => x t i) T
    let gx := sampleCoordinateMeanSquare (fun t => x t j) T
    let fe := sampleCoordinateMeanSquare (fun t => y t i - x t i) T
    let ge := sampleCoordinateMeanSquare (fun t => y t j - x t j) T
    |paperLagMoment y T lag i j - paperLagMoment x T lag i j| ≤
      Real.sqrt (fe*gx) + Real.sqrt (fx*ge) + Real.sqrt (fe*ge) := by
  dsimp only
  let S := Finset.range (T-lag)
  let A (t : ℕ) := (y (t+lag+1) i - x (t+lag+1) i) * x (t+1) j
  let B (t : ℕ) := x (t+lag+1) i * (y (t+1) j - x (t+1) j)
  let C (t : ℕ) := (y (t+lag+1) i - x (t+lag+1) i) * (y (t+1) j - x (t+1) j)
  have hpoint (t : ℕ) :
      y (t+lag+1) i * y (t+1) j - x (t+lag+1) i * x (t+1) j = A t + B t + C t := by
    unfold A B C
    ring
  have he :
      paperLagMoment y T lag i j - paperLagMoment x T lag i j =
        (T : ℝ)⁻¹ * (∑ t ∈ S, A t) + (T : ℝ)⁻¹ * (∑ t ∈ S, B t) +
          (T : ℝ)⁻¹ * (∑ t ∈ S, C t) := by
    simp only [paperLagMoment, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      ← mul_sub, ← Finset.sum_sub_distrib, hpoint, S]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact sampleLagCross_abs_le (fun t => y t i - x t i) (fun t => x t j) T lag
    · exact sampleLagCross_abs_le (fun t => x t i) (fun t => y t j - x t j) T lag
  · exact sampleLagCross_abs_le (fun t => y t i - x t i) (fun t => y t j - x t j) T lag

section LoadingProjection

open scoped Matrix.Norms.Frobenius

/-- Deterministic stability of the two-sided factor projection once both
estimated loading bases have been aligned. The loadings need not be
independent of the matrix being projected. -/
theorem alignedLoadingProjection_sub_le {d₁ d₂ r₁ r₂ : ℕ}
    (X : Matrix (Fin d₁) (Fin d₂) ℝ)
    (L Lhat : Matrix (Fin d₁) (Fin r₁) ℝ) (R Rhat : Matrix (Fin d₂) (Fin r₂) ℝ) :
    ‖Lhatᵀ * X * Rhat - Lᵀ * X * R‖ ≤
      (‖Lhat-L‖ * ‖Rhat‖ + ‖L‖ * ‖Rhat-R‖) * ‖X‖ := by
  have he : Lhatᵀ * X * Rhat - Lᵀ * X * R =
      (Lhat-L)ᵀ * X * Rhat + Lᵀ * X * (Rhat-R) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h₁ := (Matrix.frobenius_norm_mul ((Lhat-L)ᵀ * X) Rhat).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul (Lhat-L)ᵀ X) (norm_nonneg _))
  have h₂ := (Matrix.frobenius_norm_mul (Lᵀ * X) (Rhat-R)).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul Lᵀ X) (norm_nonneg _))
  simp only [Matrix.frobenius_norm_transpose] at h₁ h₂
  rw [he]
  calc
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

end LoadingProjection

/-- The same sum as in the body of the paper with the number of pairs as
denominator, as in Proposition 3. -/
def paperLagMomentByPairs {k : ℕ} (x : ℕ → Fin k → ℝ) (T lag : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (((T-lag : ℕ) : ℝ)⁻¹) •
    ∑ t ∈ Finset.range (T-lag), Matrix.vecMulVec (x (t+lag+1)) (x (t+1))

theorem paperLagMoment_eq_byPairs {k : ℕ} (x : ℕ → Fin k → ℝ) (T lag : ℕ) :
    paperLagMoment x T lag = (((T-lag : ℕ) : ℝ) / (T : ℝ)) • paperLagMomentByPairs x T lag := by
  by_cases h : T-lag = 0
  · simp [paperLagMoment, paperLagMomentByPairs, h]
  · have hn : ((T-lag : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
    unfold paperLagMoment paperLagMomentByPairs
    rw [smul_smul]
    have hc : ((T-lag : ℕ) : ℝ) / (T : ℝ) * ((T-lag : ℕ) : ℝ)⁻¹ = (T : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn, one_mul]
    rw [hc]

/-- Proposition 3's rates on the Gaussian witness sequence with
dimension and signal strength T+2 and noise scale one. -/
def paperProposition3Rate (lag T : ℕ) : ℝ :=
  Real.sqrt ((T+2 : ℕ) : ℝ) / (((T+2 : ℕ) : ℝ) * Real.sqrt (T : ℝ)) +
    (if lag = 0 then (((T+2 : ℕ) : ℝ)^2)⁻¹ else 0)

theorem paperProposition3Rate_nonneg (lag T : ℕ) : 0 ≤ paperProposition3Rate lag T := by
  unfold paperProposition3Rate
  split_ifs <;> positivity

theorem paperProposition3Rate_le_two_div (lag : ℕ) {T : ℕ} (hT : 0 < T) :
    paperProposition3Rate lag T ≤ 2 / (T : ℝ) := by
  let t : ℝ := T
  let d : ℝ := ((T+2 : ℕ) : ℝ)
  have ht : 0 < t := Nat.cast_pos.mpr hT
  have hd : 0 < d := by unfold d; positivity
  have hdt : t ≤ d := by dsimp [d,t]; push_cast; linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have he : Real.sqrt d / (d * Real.sqrt t) ≤ 1/t := by
    apply (div_le_div_iff₀ (mul_pos hd hs) ht).mpr
    calc
      Real.sqrt d * t = (Real.sqrt d * Real.sqrt t) * Real.sqrt t := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt ht.le]
      _ ≤ (Real.sqrt d * Real.sqrt d) * Real.sqrt t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt) (Real.sqrt_nonneg _)) hs.le
      _ = 1 * (d * Real.sqrt t) := by rw [← pow_two, Real.sq_sqrt hd.le, one_mul]
  have hsq : (d^2)⁻¹ ≤ 1/t := by
    rw [← one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hd) ht).mpr
    have hcast : d = t+2 := by simp [d,t]
    rw [hcast]
    nlinarith [sq_nonneg t]
  change Real.sqrt d / (d * Real.sqrt t) + (if lag = 0 then (d^2)⁻¹ else 0) ≤ 2/t
  calc
    _ ≤ 1/t + 1/t := add_le_add he (by split_ifs <;> first | exact hsq | positivity)
    _ = _ := by ring

theorem paperProposition3Rate_rootT_tendsto (lag : ℕ) :
    Tendsto (fun T : ℕ => Real.sqrt (T : ℝ) * paperProposition3Rate lag T) atTop (𝓝 0) := by
  have hInv : Tendsto (fun T : ℕ => (Real.sqrt (T : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun T : ℕ => 2/Real.sqrt (T : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun T =>
    mul_nonneg (Real.sqrt_nonneg _) (paperProposition3Rate_nonneg lag T)) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr ht
  calc
    _ ≤ Real.sqrt (T : ℝ) * (2/(T : ℝ)) :=
      mul_le_mul_of_nonneg_left (paperProposition3Rate_le_two_div lag hT) hs.le
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt ht.le]

/-- An explicit interface to the published first-stage moment rate.
This transfers a bound on the aligned factors with denominator T-lag to
the exact common-denominator T criterion, with varying observation spaces. -/
theorem paperLagMoment_rootT_of_proposition3
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (P : (T : ℕ) → Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)]
    {k : ℕ} (estimated aligned : (T : ℕ) → Ω T → ℕ → Fin k → ℝ)
    (lag : ℕ)
    (hRate : UniformEntryBigO P
      (fun T ω => paperLagMomentByPairs (estimated T ω) T lag -
        paperLagMomentByPairs (aligned T ω) T lag) (paperProposition3Rate lag)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T => (P T).real {ω | ∃ i j, ε < Real.sqrt (T : ℝ) *
        |paperLagMoment (estimated T ω) T lag i j - paperLagMoment (aligned T ω) T lag i j|})
        atTop (𝓝 0) := by
  let X (T : ℕ) (ω : Ω T) := Real.sqrt (T : ℝ) •
    (paperLagMoment (estimated T ω) T lag - paperLagMoment (aligned T ω) T lag)
  let r (T : ℕ) := Real.sqrt (T : ℝ) * paperProposition3Rate lag T
  have hX : UniformEntryBigO P X r := by
    intro δ hδ
    obtain ⟨C, hC, hprob⟩ := hRate δ hδ
    refine ⟨C,hC,?_⟩
    filter_upwards [hprob, eventually_gt_atTop (0 : ℕ)] with T hlarge hT
    have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    let q := ((T-lag : ℕ) : ℝ) / (T : ℝ)
    have hq₀ : 0 ≤ q := by dsimp [q]; positivity
    have hq₁ : q ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast Nat.sub_le T lag)
    have hqabs : |((T-lag : ℕ) : ℝ) / (T : ℝ)| ≤ 1 := by
      change |q| ≤ 1
      rw [abs_of_nonneg hq₀]
      exact hq₁
    refine (measureReal_mono ?_).trans hlarge
    rintro ω ⟨i,j,hω⟩
    have he : |X T ω i j| ≤ Real.sqrt (T : ℝ) *
        |(paperLagMomentByPairs (estimated T ω) T lag -
          paperLagMomentByPairs (aligned T ω) T lag) i j| := by
      simp only [X, paperLagMoment_eq_byPairs, ← smul_sub, Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact mul_le_of_le_one_left (abs_nonneg _) hqabs
    refine ⟨i,j,?_⟩
    by_contra hn
    have hh := he.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hn) (Real.sqrt_nonneg _))
    rw [mul_left_comm] at hh
    exact (not_lt_of_ge hh) hω
  intro ε hε
  simpa only [X, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] using
    uniformEntryBigO_tendsto_zero P X r hX (paperProposition3Rate_rootT_tendsto lag) hε

/-- The same rotation at every time conjugates the entire lag matrix. -/
theorem paperLagMoment_linear_change {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (x : ℕ → Fin k → ℝ) (T lag : ℕ) :
    paperLagMoment (fun t => Q *ᵥ x t) T lag = Q * paperLagMoment x T lag * Qᵀ := by
  simp only [paperLagMoment, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

def factorVector (F : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 4) : ℝ :=
  F (rowIndex i) (colIndex i)

theorem factorVector_rotated (R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 4 → ℝ) :
    factorVector (R₁ * factorMatrix x * R₂ᵀ) = transitionOfPair R₁ R₂ *ᵥ x := by
  have h00 : factorMatrix x 0 0 = x 0 := rfl
  have h10 : factorMatrix x 1 0 = x 1 := rfl
  have h01 : factorMatrix x 0 1 = x 2 := rfl
  have h11 : factorMatrix x 1 1 = x 3 := rfl
  funext i
  fin_cases i <;>
    norm_num [factorVector, transitionOfPair, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, rowIndex, colIndex, Fin.sum_univ_succ, h00, h10, h01, h11] <;> ring

/-- Exact correspondence with the two matrix rotations in Proposition 3. -/
theorem paperLagMoment_rotated_factors (R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℕ → Fin 4 → ℝ) (T lag : ℕ) :
    paperLagMoment (fun t => factorVector (R₁ * factorMatrix (x t) * R₂ᵀ)) T lag =
      transitionOfPair R₁ R₂ * paperLagMoment x T lag * (transitionOfPair R₁ R₂)ᵀ := by
  simp_rw [factorVector_rotated]
  exact paperLagMoment_linear_change _ _ _ _

theorem orthogonalConjugate_inv {k : ℕ} (Q G : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Qᵀ*Q = 1) (hG : IsUnit G.det) :
    (Q*G*Qᵀ)⁻¹ = Q*G⁻¹*Qᵀ := by
  have hQ' : Q*Qᵀ = 1 := mul_eq_one_comm.mp hQ
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc G G⁻¹,
    Matrix.mul_nonsing_inv G hG, Matrix.one_mul, hQ']

/-- A common orthogonal change of coordinates preserves the exact residual
loss used in both original moment estimators. -/
theorem sampleProjectionLoss_orthogonal_change {k : ℕ}
    (Q G Y C B : Matrix (Fin k) (Fin k) ℝ) (hQ : Qᵀ*Q = 1) :
    sampleProjectionLoss (Q*G*Qᵀ) (Q*Y*Qᵀ) (Q*C*Qᵀ) (Q*B*Qᵀ) =
      sampleProjectionLoss G Y C B := by
  let F := B*G-Y
  have hmul (A D : Matrix (Fin k) (Fin k) ℝ) :
      (Q*A*Qᵀ)*(Q*D*Qᵀ) = Q*(A*D)*Qᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  have hr : (Q*B*Qᵀ)*(Q*G*Qᵀ)-Q*Y*Qᵀ = Q*F*Qᵀ := by
    rw [hmul]
    simp only [F, Matrix.mul_sub, Matrix.sub_mul]
  change Matrix.trace
    (((Q*B*Qᵀ)*(Q*G*Qᵀ)-Q*Y*Qᵀ)*(Q*C*Qᵀ)*
      ((Q*B*Qᵀ)*(Q*G*Qᵀ)-Q*Y*Qᵀ)ᵀ) = Matrix.trace (F*C*Fᵀ)
  have htranspose : (Q*F*Qᵀ)ᵀ = Q*Fᵀ*Qᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hr, htranspose, hmul, hmul]
  rw [Matrix.trace_mul_comm (Q * (F*C*Fᵀ)) Qᵀ, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

private theorem transitionOfPair_transpose (L R : Matrix (Fin 2) (Fin 2) ℝ) :
    transitionOfPair Lᵀ Rᵀ = (transitionOfPair L R)ᵀ := by
  ext i j
  rfl

private theorem transitionOfPair_one :
    transitionOfPair (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionOfPair, Matrix.one_apply, rowIndex, colIndex]

set_option maxHeartbeats 700000 in
private theorem transitionOfPair_mul (L R A B : Matrix (Fin 2) (Fin 2) ℝ) :
    transitionOfPair (L*A) (R*B) = transitionOfPair L R * transitionOfPair A B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionOfPair, Matrix.mul_apply, rowIndex, colIndex, Fin.sum_univ_succ] <;> ring

theorem transitionOfPair_orthogonal (R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : R₁ᵀ*R₁ = 1) (h₂ : R₂ᵀ*R₂ = 1) :
    (transitionOfPair R₁ R₂)ᵀ * transitionOfPair R₁ R₂ = 1 := by
  rw [← transitionOfPair_transpose, ← transitionOfPair_mul, h₁, h₂, transitionOfPair_one]

/-- Rotating the factors and the two candidates by the same pair of rotations
leaves equations (9) and (12) unchanged, including the inverse moment metric. -/
theorem sampleProjectionLoss_rotated_pair (R₁ R₂ L R : Matrix (Fin 2) (Fin 2) ℝ)
    (G Y G₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (h₁ : R₁ᵀ*R₁ = 1) (h₂ : R₂ᵀ*R₂ = 1) (hG : IsUnit G₀.det) :
    let Q := transitionOfPair R₁ R₂
    sampleProjectionLoss (Q*G*Qᵀ) (Q*Y*Qᵀ) (Q*G₀*Qᵀ)⁻¹
      (transitionOfPair (R₁*L*R₁ᵀ) (R₂*R*R₂ᵀ)) =
      sampleProjectionLoss G Y G₀⁻¹ (transitionOfPair L R) := by
  intro Q
  have hQ : Qᵀ*Q = 1 := transitionOfPair_orthogonal R₁ R₂ h₁ h₂
  have hB : transitionOfPair (R₁*L*R₁ᵀ) (R₂*R*R₂ᵀ) = Q * transitionOfPair L R * Qᵀ := by
    rw [transitionOfPair_mul, transitionOfPair_mul, transitionOfPair_transpose]
  rw [hB, orthogonalConjugate_inv Q G₀ hQ hG]
  exact sampleProjectionLoss_orthogonal_change _ _ _ _ _ hQ

private theorem square_energy_eq_trace {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (∑ i, ∑ j, (A i j)^2) = (Aᵀ*A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

theorem orthogonalConjugate_energy {k : ℕ} (Q A : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Qᵀ*Q = 1) :
    (∑ i, ∑ j, ((Q*A*Qᵀ) i j)^2) = ∑ i, ∑ j, (A i j)^2 := by
  rw [square_energy_eq_trace, square_energy_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  rw [← Matrix.mul_assoc Aᵀ A, ← Matrix.mul_assoc Q (Aᵀ*A)]
  rw [Matrix.trace_mul_comm (Q*(Aᵀ*A)) Qᵀ, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- The unit-norm convention for the left coefficient is preserved, so
orthogonal alignment transports the original global minimizer predicate. -/
theorem normalizedProjectionMinimizer_rotated_pair
    (R₁ R₂ L R : Matrix (Fin 2) (Fin 2) ℝ) (G Y G₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (h₁ : R₁ᵀ*R₁ = 1) (h₂ : R₂ᵀ*R₂ = 1) (hG : IsUnit G₀.det) :
    let Q := transitionOfPair R₁ R₂
    normalizedProjectionMinimizer (Q*G*Qᵀ) (Q*Y*Qᵀ) (Q*G₀*Qᵀ)⁻¹
      (R₁*L*R₁ᵀ) (R₂*R*R₂ᵀ) ↔
      normalizedProjectionMinimizer G Y G₀⁻¹ L R := by
  intro Q
  have hR₁ : R₁*R₁ᵀ = 1 := mul_eq_one_comm.mp h₁
  have hR₂ : R₂*R₂ᵀ = 1 := mul_eq_one_comm.mp h₂
  have hpre (U A : Matrix (Fin 2) (Fin 2) ℝ) (hU : U*Uᵀ = 1) :
      U*(Uᵀ*A*U)*Uᵀ = A := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hU, Matrix.one_mul, Matrix.mul_one]
  have hLoss := fun L' R' => sampleProjectionLoss_rotated_pair R₁ R₂ L' R' G Y G₀ h₁ h₂ hG
  constructor
  · rintro ⟨hNorm,hMin⟩
    refine ⟨(orthogonalConjugate_energy R₁ L h₁).symm.trans hNorm, ?_⟩
    intro L' R' hUnit
    have h := hMin (R₁*L'*R₁ᵀ) (R₂*R'*R₂ᵀ)
      ((orthogonalConjugate_energy R₁ L' h₁).trans hUnit)
    change _ ≤ _ at h
    rw [hLoss L R, hLoss L' R'] at h
    exact h
  · rintro ⟨hNorm,hMin⟩
    refine ⟨(orthogonalConjugate_energy R₁ L h₁).trans hNorm, ?_⟩
    intro L' R' hUnit
    have hNorm' : (∑ i, ∑ j, ((R₁ᵀ*L'*R₁) i j)^2) = 1 := by
      simpa only [Matrix.transpose_transpose] using
        (orthogonalConjugate_energy R₁ᵀ L' (by simpa only [Matrix.transpose_transpose] using hR₁)).trans hUnit
    have h := hMin (R₁ᵀ*L'*R₁) (R₂ᵀ*R'*R₂) hNorm'
    rw [← hLoss L R, ← hLoss (R₁ᵀ*L'*R₁) (R₂ᵀ*R'*R₂),
      hpre R₁ L' hR₁, hpre R₂ R' hR₂] at h
    exact h

theorem observedSequence_strong_signal :
    Tendsto (fun T : ℕ => ((T : ℝ)^(1/4 : ℝ) + Real.sqrt ((T+2 : ℕ) : ℝ)) /
      ((T+2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := strong_signal_example.comp (tendsto_add_atTop_nat 2)
  refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ h
  refine Eventually.of_forall fun T => ?_
  change ((T : ℝ)^(1/4 : ℝ) + Real.sqrt ((T+2 : ℕ) : ℝ)) / ((T+2 : ℕ) : ℝ) ≤
    ((((T+2 : ℕ) : ℝ))^(1/4 : ℝ) + Real.sqrt ((T+2 : ℕ) : ℝ)) / ((T+2 : ℕ) : ℝ)
  have hbase : (T : ℝ) ≤ ((T+2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T 2
  have hp : (T : ℝ)^(1/4 : ℝ) ≤ (((T+2 : ℕ) : ℝ))^(1/4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg T) hbase (by norm_num : (0 : ℝ) ≤ 1/4)
  exact div_le_div_of_nonneg_right (add_le_add hp (le_refl (Real.sqrt ((T+2 : ℕ) : ℝ))))
    (Nat.cast_nonneg (T+2))

abbrev ObservedLoadingFit (T : ℕ) :=
  (Fin T → Matrix (Fin (T+2)) (Fin (T+2)) ℝ) → Matrix (Fin (T+2)) (Fin 2) ℝ

/-- The paper's first-stage factor projection, with each fitted loading
computed from the observed sample and held fixed throughout the projection. -/
def estimatedFactorVector (fit₁ fit₂ : (T : ℕ) → ObservedLoadingFit T)
    (T : ℕ) (ω : ObservationPath T) (t : ℕ) : Fin 4 → ℝ :=
  let X : Fin T → Matrix (Fin (T+2)) (Fin (T+2)) ℝ :=
    fun s => observedMatrix T (s.val+1) ω
  factorVector (((T+2 : ℕ) : ℝ)⁻¹ • ((fit₁ T X)ᵀ * observedMatrix T t ω * fit₂ T X))

def rotatedTrueFactorVector (R₁ R₂ : (T : ℕ) → ObservationPath T → Matrix (Fin 2) (Fin 2) ℝ)
    (T : ℕ) (ω : ObservationPath T) (t : ℕ) : Fin 4 → ℝ :=
  factorVector (R₁ T ω * factorMatrix (fun i => gaussianFactor t i ω.1) * (R₂ T ω)ᵀ)

/-- On the actual Gaussian observation model, the published Proposition 3
bound implies negligible error for the criterion's exact sample moments. -/
theorem observationLagMoment_rootT_of_proposition3
    (fit₁ fit₂ : (T : ℕ) → ObservedLoadingFit T)
    (R₁ R₂ : (T : ℕ) → ObservationPath T → Matrix (Fin 2) (Fin 2) ℝ)
    (lag : ℕ)
    (hRate : UniformEntryBigO observationLaw
      (fun T ω => paperLagMomentByPairs (estimatedFactorVector fit₁ fit₂ T ω) T lag -
        paperLagMomentByPairs (rotatedTrueFactorVector R₁ R₂ T ω) T lag)
      (paperProposition3Rate lag)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T => (observationLaw T).real {ω | ∃ i j, ε < Real.sqrt (T : ℝ) *
        |paperLagMoment (estimatedFactorVector fit₁ fit₂ T ω) T lag i j -
          paperLagMoment (rotatedTrueFactorVector R₁ R₂ T ω) T lag i j|})
        atTop (𝓝 0) :=
  paperLagMoment_rootT_of_proposition3 observationLaw (estimatedFactorVector fit₁ fit₂)
    (rotatedTrueFactorVector R₁ R₂) lag hRate

end

end PoetFormal.DynamicMatrixFactor
