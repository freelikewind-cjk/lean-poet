import PoetFormal.DynamicMatrixFactorTIPUPIteration

/-! A measurable rank-two orthogonal alignment from the estimated loading
projector. The triangular correction is the two-dimensional QR factorization
written in the coordinates of the fitted frame. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private def loadingSchur (B : M₂) : ℝ := B 1 1 - B 0 1 ^ 2 / B 0 0

private def loadingCorrection (B : M₂) : M₂ :=
  !![(Real.sqrt (B 0 0))⁻¹, -(B 0 1)/(B 0 0*Real.sqrt (loadingSchur B));
     0, (Real.sqrt (loadingSchur B))⁻¹]

/-- Right multiplication aligns the fitted frame `V` with the true frame `U`. -/
def tipupLoadingAlignment {d : ℕ} (U V : Matrix (Fin (d+2)) (Fin 2) ℝ) : M₂ :=
  let C := Vᵀ*U
  let B := Cᵀ*C
  if 0 < B 0 0 ∧ 0 < loadingSchur B then C*loadingCorrection B else 1

private theorem loadingCorrection_gram (B : M₂) (hB : Bᵀ = B)
    (ha : 0 < B 0 0) (hc : 0 < loadingSchur B) :
    (loadingCorrection B)ᵀ*B*loadingCorrection B = 1 := by
  let a := B 0 0
  let b := B 0 1
  let c := loadingSchur B
  let x := Real.sqrt a
  let y := Real.sqrt c
  let H : M₂ := !![x,b/x; 0,y]
  let D := loadingCorrection B
  have hx : 0 < x := Real.sqrt_pos.mpr ha
  have hy : 0 < y := Real.sqrt_pos.mpr hc
  have hx2 : x*x = a := by simpa only [pow_two] using Real.sq_sqrt ha.le
  have hy2 : y*y = c := by simpa only [pow_two] using Real.sq_sqrt hc.le
  have h₁₀ : B 1 0 = b := congrArg (fun A : M₂ => A 0 1) hB
  have hH : Hᵀ*H = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
    · change x*x+0*0 = a
      simpa only [zero_mul,add_zero] using hx2
    · change x*(b/x)+0*y = b
      simpa only [zero_mul,add_zero] using mul_div_cancel₀ b hx.ne'
    · change (b/x)*x+y*0 = B 1 0
      rw [mul_zero,add_zero,div_mul_cancel₀ _ hx.ne',h₁₀]
    · change (b/x)*(b/x)+y*y = B 1 1
      rw [hy2, div_mul_div_comm, hx2]
      change b*b/a + (B 1 1 - b^2/a) = B 1 1
      ring
  have hD : H*D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two]
    · change x*x⁻¹+(b/x)*0 = 1
      simpa only [mul_zero,add_zero] using mul_inv_cancel₀ hx.ne'
    · change x*(-b/(a*y))+(b/x)*y⁻¹ = 0
      rw [← hx2]
      field_simp [hx.ne',hy.ne']
      ring
    · change 0*x⁻¹+y*0 = 0
      ring
    · change 0*(-b/(a*y))+y*y⁻¹ = 1
      simpa only [zero_mul,zero_add] using mul_inv_cancel₀ hy.ne'
  change Dᵀ*B*D = 1
  rw [← hH]
  calc
    Dᵀ*(Hᵀ*H)*D = (H*D)ᵀ*(H*D) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = 1 := by rw [hD,Matrix.transpose_one,Matrix.one_mul]

theorem tipupLoadingAlignment_orthonormal {d : ℕ} (U V : Matrix (Fin (d+2)) (Fin 2) ℝ) :
    (tipupLoadingAlignment U V)ᵀ*tipupLoadingAlignment U V = 1 := by
  let C := Vᵀ*U
  let B := Cᵀ*C
  let D := loadingCorrection B
  have hB : Bᵀ = B := by simp [B,Matrix.transpose_mul]
  change (if 0 < B 0 0 ∧ 0 < loadingSchur B then C*D else 1)ᵀ *
    (if 0 < B 0 0 ∧ 0 < loadingSchur B then C*D else 1) = 1
  split_ifs with h
  · calc
      (C*D)ᵀ*(C*D) = Dᵀ*B*D := by simp only [B,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = 1 := loadingCorrection_gram B hB h.1 h.2
  · simp

theorem tipupLoadingAlignment_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (U V : Ω → Matrix (Fin (d+2)) (Fin 2) ℝ) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω => tipupLoadingAlignment (U ω) (V ω)) := by
  let C (ω : Ω) := (V ω)ᵀ*U ω
  let B (ω : Ω) := (C ω)ᵀ*C ω
  have hC : Measurable C := matrix_mul_measurable _ _ (matrix_transpose_measurable _ hV) hU
  have hB : Measurable B := matrix_mul_measurable _ _ (matrix_transpose_measurable _ hC) hC
  have hb (i j : Fin 2) : Measurable (fun ω => B ω i j) := Matrix.measurable_apply.comp hB
  have hs : Measurable (fun ω => loadingSchur (B ω)) :=
    (hb 1 1).sub (((hb 0 1).pow_const 2).div (hb 0 0))
  have hD : Measurable (fun ω => loadingCorrection (B ω)) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact ((hb 0 0).sqrt).inv
    · exact (hb 0 1).neg.div ((hb 0 0).mul hs.sqrt)
    · exact measurable_const
    · exact hs.sqrt.inv
  exact (matrix_mul_measurable _ _ hC hD).ite
    ((measurableSet_lt measurable_const (hb 0 0)).inter (measurableSet_lt measurable_const hs)) measurable_const

private theorem inv_sqrt_sub_one_abs_le {a : ℝ} (ha : (1 : ℝ)/4 ≤ a) :
    |(Real.sqrt a)⁻¹-1| ≤ 2 * |a-1| := by
  have hs₀ : 0 ≤ a := by linarith only [ha]
  have hs : (1 : ℝ)/2 ≤ Real.sqrt a := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hs₀]
    norm_num
    exact ha
  have hp : 0 < Real.sqrt a := by linarith only [hs]
  have hGap : |Real.sqrt a-1| ≤ |a-1| := by
    calc
      _ ≤ |Real.sqrt a-1| * (Real.sqrt a+1) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hs])
      _ = _ := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a+1),← abs_mul]
        congr 1
        nlinarith only [Real.sq_sqrt hs₀]
  rw [show (Real.sqrt a)⁻¹-1 = (1-Real.sqrt a)/Real.sqrt a by field_simp [hp.ne'],
    abs_div,abs_of_pos hp,abs_sub_comm 1]
  calc
    _ ≤ |a-1| / Real.sqrt a := div_le_div_of_nonneg_right hGap hp.le
    _ ≤ |a-1| / ((1 : ℝ)/2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hs
    _ = _ := by ring

private theorem frobenius_finTwo_bound (A : M₂) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ i j, |A i j| ≤ c) : ‖A‖ ≤ 2*c := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← matrixFrobenius_eq_norm,matrixFrobenius_sq,matrixEntrySquareSum]
  calc
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, c^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
    _ = _ := by simp; ring

private theorem loadingCorrection_local (B : M₂) (hNear : ‖B-1‖ ≤ 1/4) :
    0 < B 0 0 ∧ 0 < loadingSchur B ∧ ‖loadingCorrection B-1‖ ≤ 8*‖B-1‖ := by
  let e := ‖B-1‖
  let a := B 0 0
  let b := B 0 1
  let c := loadingSchur B
  have he : 0 ≤ e := norm_nonneg _
  have ha : |a-1| ≤ e := by
    have h := matrix_entry_abs_le_frobenius (B-1) 0 0
    change |a-1| ≤ matrixFrobenius (B-1) at h
    simpa only [matrixFrobenius_eq_norm,e] using h
  have hb : |b| ≤ e := by
    have h := matrix_entry_abs_le_frobenius (B-1) 0 1
    change |b-0| ≤ matrixFrobenius (B-1) at h
    simpa only [sub_zero,matrixFrobenius_eq_norm,e] using h
  have hx : |B 1 1-1| ≤ e := by
    have h := matrix_entry_abs_le_frobenius (B-1) 1 1
    change |B 1 1-1| ≤ matrixFrobenius (B-1) at h
    simpa only [matrixFrobenius_eq_norm,e] using h
  have haHalf : (1 : ℝ)/2 ≤ a := by linarith only [(abs_le.mp ha).1,hNear]
  have haPos : 0 < a := by linarith only [haHalf]
  have hq : 0 ≤ b^2/a := div_nonneg (sq_nonneg _) haPos.le
  have hq' : b^2/a ≤ e := by
    apply (div_le_iff₀ haPos).2
    calc
      b^2 = |b|^2 := (sq_abs b).symm
      _ ≤ e^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ ≤ e*a := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith only [hNear,haHalf]) he
  have hc : |c-1| ≤ 2*e := by
    change |(B 1 1-b^2/a)-1| ≤ 2*e
    rw [show (B 1 1-b^2/a)-1 = (B 1 1-1) - b^2/a by ring]
    have h := abs_sub (B 1 1-1) (b^2/a)
    rw [abs_of_nonneg hq] at h
    linarith only [h,hx,hq']
  have hcHalf : (1 : ℝ)/2 ≤ c := by linarith only [(abs_le.mp hc).1,hNear]
  have hcPos : 0 < c := by linarith only [hcHalf]
  have hy : (1 : ℝ)/2 ≤ Real.sqrt c := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hcPos.le]
    linarith only [hcHalf]
  have h01 : |-b/(a*Real.sqrt c)| ≤ 4*e := by
    have hd : (1 : ℝ)/4 ≤ a*Real.sqrt c := by
      have h := mul_le_mul haHalf hy (by norm_num) haPos.le
      norm_num at h ⊢
      exact h
    have hdPos : 0 < a*Real.sqrt c := by linarith only [hd]
    rw [abs_div,abs_neg,abs_of_pos hdPos]
    calc
      _ ≤ e/(a*Real.sqrt c) := div_le_div_of_nonneg_right hb hdPos.le
      _ ≤ e/((1 : ℝ)/4) := div_le_div_of_nonneg_left he (by norm_num) hd
      _ = _ := by ring
  refine ⟨haPos,hcPos,?_⟩
  have hD : ‖loadingCorrection B-1‖ ≤ 2*(4*e) := by
    apply frobenius_finTwo_bound _ (by positivity)
    intro i j
    fin_cases i <;> fin_cases j
    · change |(Real.sqrt a)⁻¹-1| ≤ 4*e
      exact (inv_sqrt_sub_one_abs_le (by linarith only [haHalf])).trans (by linarith only [ha,he])
    · simpa [loadingCorrection,a,b,c,Matrix.sub_apply,Matrix.one_apply] using h01
    · simp [loadingCorrection,Matrix.sub_apply,he]
    · change |(Real.sqrt c)⁻¹-1| ≤ 4*e
      exact (inv_sqrt_sub_one_abs_le (by linarith only [hcHalf])).trans (by linarith only [hc])
  convert hD using 1
  dsimp only [e]
  ring

private theorem orthonormalFrame_norm_le_two {d : ℕ} (U : Matrix (Fin (d+2)) (Fin 2) ℝ)
    (hU : Uᵀ*U = 1) : ‖U‖ ≤ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [← matrixFrobenius_eq_norm,← trace_transpose_mul_eq_energy,hU,Matrix.trace_one]
  norm_num

/-- Projector consistency yields aligned-frame consistency at the same rate.
The bound is global because the two orthonormal frames are uniformly bounded. -/
theorem tipupLoadingAlignment_error_le {d : ℕ} (U V : Matrix (Fin (d+2)) (Fin 2) ℝ)
    (hU : Uᵀ*U = 1) (hV : Vᵀ*V = 1) :
    ‖V*tipupLoadingAlignment U V-U‖ ≤ 300*‖U*Uᵀ-V*Vᵀ‖ := by
  let P := U*Uᵀ
  let Q := V*Vᵀ
  let e := ‖P-Q‖
  let C := Vᵀ*U
  let B := Cᵀ*C
  let D := loadingCorrection B
  let R := tipupLoadingAlignment U V
  have he : 0 ≤ e := norm_nonneg _
  have hUn := orthonormalFrame_norm_le_two U hU
  have hVn := orthonormalFrame_norm_le_two V hV
  have hT (W : Matrix (Fin (d+2)) (Fin 2) ℝ) : ‖Wᵀ‖ = ‖W‖ := Matrix.frobenius_norm_transpose W
  by_cases hsmall : e ≤ 1/16
  · have hP : P*U = U := by simp [P,Matrix.mul_assoc,hU]
    have hC : Cᵀ*C = Uᵀ*(Q*U) := by
      simp only [C,Q,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    have hB : B-1 = Uᵀ*((Q-P)*U) := by
      change Cᵀ*C-1 = _
      rw [Matrix.sub_mul,Matrix.mul_sub,hC,hP,hU]
    have hBnorm : ‖B-1‖ ≤ 4*e := by
      rw [hB]
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      have hInner := (Matrix.frobenius_norm_mul (Q-P) U).trans
        (mul_le_mul_of_nonneg_left hUn (norm_nonneg _))
      rw [norm_sub_rev Q P] at hInner
      rw [hT]
      exact (mul_le_mul hUn hInner (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    obtain ⟨ha,hc,hD⟩ := loadingCorrection_local B (by linarith only [hBnorm,hsmall])
    have hR : R = C*D := ite_eq_left ⟨ha,hc⟩
    have hQ : ‖Q‖ ≤ 4 := by
      refine (Matrix.frobenius_norm_mul V Vᵀ).trans ?_
      rw [hT]
      exact (mul_le_mul hVn hVn (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hQU : ‖Q*U‖ ≤ 8 := (Matrix.frobenius_norm_mul _ _).trans
      ((mul_le_mul hQ hUn (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    have hErr : V*R-U = (Q*U)*(D-1)+(Q-P)*U := by
      rw [hR,show V*(C*D) = Q*U*D by simp [C,Q,Matrix.mul_assoc],Matrix.mul_sub,
        Matrix.mul_one,Matrix.sub_mul,hP]
      abel
    have h₁ : ‖(Q*U)*(D-1)‖ ≤ 256*e := by
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      have hD' : ‖D-1‖ ≤ 32*e := by linarith only [hD,hBnorm]
      exact (mul_le_mul hQU hD' (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have h₂ : ‖(Q-P)*U‖ ≤ 2*e := by
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      rw [norm_sub_rev Q P]
      exact (mul_le_mul_of_nonneg_left hUn he).trans_eq (mul_comm _ _)
    change ‖V*R-U‖ ≤ 300*e
    rw [hErr]
    exact (norm_add_le _ _).trans (by linarith only [h₁,h₂,he])
  · have hR : ‖R‖ ≤ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
      rw [← matrixFrobenius_eq_norm,← trace_transpose_mul_eq_energy,
        tipupLoadingAlignment_orthonormal U V,Matrix.trace_one]
      norm_num
    have h : ‖V*R‖ ≤ 4 := (Matrix.frobenius_norm_mul _ _).trans
      ((mul_le_mul hVn hR (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    change ‖V*R-U‖ ≤ 300*e
    exact (norm_sub_le _ _).trans (by linarith only [h,hUn,lt_of_not_ge hsmall])

theorem gaussianTIPUPOneSweep_alignment_rate (columns : Bool) :
    BoundedInProbability observationLaw (fun T ω =>
      let V := if columns then (gaussianTIPUPOneSweep T ω).2 else (gaussianTIPUPOneSweep T ω).1
      let U := coordinateLoading T
      (T : ℝ)*‖V*tipupLoadingAlignment U V-U‖) := by
  let V (T : ℕ) (ω : ObservationPath T) :=
    if columns then (gaussianTIPUPOneSweep T ω).2 else (gaussianTIPUPOneSweep T ω).1
  have hOrth (T : ℕ) (ω : ObservationPath T) : (V T ω)ᵀ*V T ω = 1 := by
    cases columns
    · exact (gaussianTIPUPOneSweep_orthonormal T ω).1
    · exact (gaussianTIPUPOneSweep_orthonormal T ω).2
  have hRate : BoundedInProbability observationLaw (fun T ω => tipupProjectorError T (V T ω)) := by
    cases columns
    · exact gaussianTIPUPOneSweep_projector_rate.1
    · exact gaussianTIPUPOneSweep_projector_rate.2
  intro δ hδ
  obtain ⟨a,ha,h⟩ := hRate δ hδ
  refine ⟨300*a,by positivity,?_⟩
  filter_upwards [h] with T hT
  refine (measureReal_mono (μ := observationLaw T) ?_ (measure_ne_top _ _)).trans hT
  intro ω hw
  let U := coordinateLoading T
  change 300*a < |(T : ℝ)*‖V T ω*tipupLoadingAlignment U (V T ω)-U‖| at hw
  change a < |(T : ℝ)*‖U*Uᵀ-V T ω*(V T ω)ᵀ‖|
  rw [abs_of_nonneg (by positivity)] at hw ⊢
  have hbound := mul_le_mul_of_nonneg_left (tipupLoadingAlignment_error_le U (V T ω)
    (coordinateLoading_orthonormal T) (hOrth T ω)) (Nat.cast_nonneg T)
  nlinarith only [hw,hbound]

private theorem tipupLagOne_congr_sample {d e : ℕ}
    (X Y : ℕ → Matrix (Fin d) (Fin e) ℝ) (T : ℕ)
    (h : ∀ t, 0 < t → t ≤ T → X t = Y t) :
    tipupLagOneCrossMoment X X T = tipupLagOneCrossMoment Y Y T := by
  simp only [tipupLagOneCrossMoment]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [h (t+1) (by omega) (by have := Finset.mem_range.mp ht; omega),
    h (t+2) (by omega) (by have := Finset.mem_range.mp ht; omega)]

/-- One sweep of the matrix iTIPUP algorithm as a function of the finite sample
accepted by the two original coefficient-estimation objectives. -/
def gaussianTIPUPLoadingFit (columns : Bool) (T : ℕ) : ObservedLoadingFit T :=
  fun sample =>
    let X (t : ℕ) := if h : t-1 < T then sample ⟨t-1,h⟩ else 0
    let Y (t : ℕ) := (X t)ᵀ
    let V := tipupLeftRankTwo (tipupLagOneCrossMoment Y Y T)
    let rowProjected (t : ℕ) := X t*V
    let row := tipupLeftRankTwo (tipupLagOneCrossMoment rowProjected rowProjected T)
    let columnProjected (t : ℕ) := Y t*row
    if columns then tipupLeftRankTwo (tipupLagOneCrossMoment columnProjected columnProjected T) else row

theorem gaussianTIPUPLoadingFit_eq_sweep (columns : Bool) (T : ℕ) (ω : ObservationPath T) :
    gaussianTIPUPLoadingFit columns T (fun s => observedMatrix T (s.val+1) ω) =
      if columns then (gaussianTIPUPOneSweep T ω).2 else (gaussianTIPUPOneSweep T ω).1 := by
  let X (t : ℕ) : Matrix (Fin (T+2)) (Fin (T+2)) ℝ :=
    if h : t-1 < T then observedMatrix T ((⟨t-1,h⟩ : Fin T).val+1) ω else 0
  let Y (t : ℕ) := (X t)ᵀ
  let rowData := observedTIPUPMode false T ω
  let colData := observedTIPUPMode true T ω
  let V := gaussianTIPUPInitialLoading true T ω
  let row := tipupLeftRankTwo (tipupLagOneCrossMoment (fun t => rowData t*V) (fun t => rowData t*V) T)
  have hX (t : ℕ) (h₁ : 0 < t) (h₂ : t ≤ T) : X t = rowData t := by
    have h : t-1 < T := by omega
    simp only [X,dite_eq_left h,show t-1+1 = t by omega]
    rfl
  have hY (t : ℕ) (h₁ : 0 < t) (h₂ : t ≤ T) : Y t = colData t := by
    rw [show Y t = (X t)ᵀ from rfl,hX t h₁ h₂]
    rfl
  have hc : tipupLeftRankTwo (tipupLagOneCrossMoment Y Y T) = V :=
    congrArg tipupLeftRankTwo (tipupLagOne_congr_sample Y colData T hY)
  have hr : tipupLeftRankTwo (tipupLagOneCrossMoment (fun t => X t*V) (fun t => X t*V) T) = row :=
    congrArg tipupLeftRankTwo (tipupLagOne_congr_sample _ _ T (fun t h₁ h₂ => by rw [hX t h₁ h₂]))
  have hcol : tipupLeftRankTwo (tipupLagOneCrossMoment (fun t => Y t*row) (fun t => Y t*row) T) =
      (gaussianTIPUPOneSweep T ω).2 :=
    congrArg tipupLeftRankTwo (tipupLagOne_congr_sample _ _ T (fun t h₁ h₂ => by rw [hY t h₁ h₂]))
  let col₀ := tipupLeftRankTwo (tipupLagOneCrossMoment Y Y T)
  let row₁ := tipupLeftRankTwo (tipupLagOneCrossMoment (fun t => X t*col₀) (fun t => X t*col₀) T)
  change (if columns then tipupLeftRankTwo (tipupLagOneCrossMoment (fun t => Y t*row₁)
    (fun t => Y t*row₁) T) else row₁) = _
  have hrow : row₁ = row := by dsimp only [row₁,col₀]; rw [hc,hr]
  rw [hrow,hcol]
  rfl

/-- Orthogonal rotations used in the paper's sample-moment comparison. -/
def gaussianTIPUPRotation (columns : Bool) : (T : ℕ) → ObservationPath T → M₂ :=
  fun T ω => tipupLoadingAlignment (coordinateLoading T)
    (gaussianTIPUPLoadingFit columns T (fun s => observedMatrix T (s.val+1) ω))

theorem gaussianTIPUPRotation_orthonormal (columns : Bool) (T : ℕ) (ω : ObservationPath T) :
    (gaussianTIPUPRotation columns T ω)ᵀ*gaussianTIPUPRotation columns T ω = 1 :=
  tipupLoadingAlignment_orthonormal _ _

theorem gaussianTIPUPRotation_measurable (columns : Bool) (T : ℕ) :
    Measurable (gaussianTIPUPRotation columns T) := by
  unfold gaussianTIPUPRotation
  simp_rw [gaussianTIPUPLoadingFit_eq_sweep]
  cases columns
  · exact tipupLoadingAlignment_measurable _ _ measurable_const (gaussianTIPUPOneSweep_measurable T).fst
  · exact tipupLoadingAlignment_measurable _ _ measurable_const (gaussianTIPUPOneSweep_measurable T).snd

private theorem rotation_norm_le_two (R : M₂) (hR : Rᵀ*R = 1) : ‖R‖ ≤ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [← matrixFrobenius_eq_norm,← trace_transpose_mul_eq_energy,hR,Matrix.trace_one]
  norm_num

/-- A bound for the errors of the exact projected-factor coordinates used in the two
sample objectives. No independence between fitted loadings and the observation is required. -/
theorem gaussianTIPUPFactor_coordinateError_le (T t : ℕ) (ω : ObservationPath T) (i : Fin 4) :
    let U := coordinateLoading T
    let V := gaussianTIPUPOneSweep T ω
    let R₁ := gaussianTIPUPRotation false T ω
    let R₂ := gaussianTIPUPRotation true T ω
    let c : ℝ := ((T+2 : ℕ) : ℝ)⁻¹
    |estimatedFactorVector (gaussianTIPUPLoadingFit false) (gaussianTIPUPLoadingFit true) T ω t i -
      rotatedTrueFactorVector (gaussianTIPUPRotation false) (gaussianTIPUPRotation true) T ω t i| ≤
      4*(2*(‖V.1*R₁-U‖+‖V.2*R₂-U‖)*‖c • observedMatrix T t ω‖ +
        ‖c • (Uᵀ*observationNoise T t ω*U)‖) := by
  let U := coordinateLoading T
  let V := gaussianTIPUPOneSweep T ω
  let R₁ := gaussianTIPUPRotation false T ω
  let R₂ := gaussianTIPUPRotation true T ω
  let W₁ := V.1*R₁
  let W₂ := V.2*R₂
  let c : ℝ := ((T+2 : ℕ) : ℝ)⁻¹
  let X := c • observedMatrix T t ω
  let N := c • (Uᵀ*observationNoise T t ω*U)
  let F := factorMatrix (fun j => gaussianFactor t j ω.1)
  have hU : Uᵀ*U = 1 := coordinateLoading_orthonormal T
  have hV₂ : V.2ᵀ*V.2 = 1 := (gaussianTIPUPOneSweep_orthonormal T ω).2
  have hR₁ : R₁ᵀ*R₁ = 1 := gaussianTIPUPRotation_orthonormal false T ω
  have hR₂ : R₂ᵀ*R₂ = 1 := gaussianTIPUPRotation_orthonormal true T ω
  have hR₁' : R₁*R₁ᵀ = 1 := mul_eq_one_comm.mp hR₁
  have hR₂' : R₂*R₂ᵀ = 1 := mul_eq_one_comm.mp hR₂
  have hW₂ : W₂ᵀ*W₂ = 1 := by
    simp only [W₂,Matrix.transpose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.2ᵀ V.2,hV₂,Matrix.one_mul,hR₂]
  let A := W₁ᵀ*X*W₂-F
  have hTrue : Uᵀ*X*U = F+N := by
    simpa only [X,Matrix.mul_smul,Matrix.smul_mul] using trueLoadingProjection_eq T t ω
  have hA : ‖A‖ ≤ 2*(‖W₁-U‖+‖W₂-U‖)*‖X‖+‖N‖ := by
    have he : A = (W₁ᵀ*X*W₂-Uᵀ*X*U)+N := by rw [hTrue]; dsimp only [A]; abel
    rw [he]
    have hb := alignedLoadingProjection_sub_le X U W₁ U W₂
    refine (norm_add_le _ _).trans (add_le_add (hb.trans ?_) le_rfl)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left (orthonormalFrame_norm_le_two W₂ hW₂) (norm_nonneg (W₁-U))
    have h₂ := mul_le_mul_of_nonneg_right (orthonormalFrame_norm_le_two U hU) (norm_nonneg (W₂-U))
    linarith only [h₁,h₂]
  have hRestore : V.1ᵀ*X*V.2-R₁*F*R₂ᵀ = R₁*A*R₂ᵀ := by
    have hLeft : R₁*W₁ᵀ = V.1ᵀ := by
      simp only [W₁,Matrix.transpose_mul]
      rw [← Matrix.mul_assoc,hR₁',Matrix.one_mul]
    have hRight : W₂*R₂ᵀ = V.2 := by
      simp only [W₂,Matrix.mul_assoc,hR₂',Matrix.mul_one]
    have he : R₁*(W₁ᵀ*X*W₂)*R₂ᵀ = V.1ᵀ*X*V.2 := by
      calc
        _ = (R₁*W₁ᵀ)*X*(W₂*R₂ᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLeft,hRight]
    rw [show R₁*A*R₂ᵀ = R₁*(W₁ᵀ*X*W₂)*R₂ᵀ - R₁*F*R₂ᵀ by
      simp [A,Matrix.mul_sub,Matrix.sub_mul],he]
  have hRot : ‖R₁*A*R₂ᵀ‖ ≤ 4*‖A‖ := by
    apply (Matrix.frobenius_norm_mul _ _).trans
    rw [Matrix.frobenius_norm_transpose]
    have h := mul_le_mul (Matrix.frobenius_norm_mul R₁ A) (rotation_norm_le_two R₂ hR₂)
      (norm_nonneg _) (by positivity)
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rotation_norm_le_two R₁ hR₁) (norm_nonneg A))
      (by norm_num : (0 : ℝ) ≤ 2)
    exact h.trans (h'.trans_eq (by ring))
  have hb (B C : M₂) : |factorVector B i - factorVector C i| ≤ ‖B-C‖ := by
    simpa only [factorVector,Matrix.sub_apply,matrixFrobenius_eq_norm] using
      (matrix_entry_abs_le_frobenius (B-C) (rowIndex i) (colIndex i))
  unfold estimatedFactorVector rotatedTrueFactorVector
  simp only [gaussianTIPUPLoadingFit_eq_sweep,Bool.false_eq_true,ite_false,ite_true]
  change |factorVector (c • (V.1ᵀ*observedMatrix T t ω*V.2)) i -
    factorVector (R₁*F*R₂ᵀ) i| ≤ _
  rw [show c • (V.1ᵀ*observedMatrix T t ω*V.2) = V.1ᵀ*X*V.2 by
    simp only [X, Matrix.mul_smul,Matrix.smul_mul]]
  refine (hb _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hA (by norm_num)))
  rw [hRestore]
  exact hRot

end
end PoetFormal.DynamicMatrixFactor
