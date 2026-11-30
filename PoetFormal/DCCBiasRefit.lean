import PoetFormal.DCCBiasForecast

/-! A uniform obstruction to absorbing the original DCC target bias into
refitted correlation parameters. On a constant-shock history the two
parameters act through the ratio a / (1 - b). -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

/-- Fixed point of the unnormalized recursion on a constant-shock run. -/
def biasRunRaw (weight : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (positive : Bool) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - weight) • S + weight • Matrix.vecMulVec
    (biasInnovation positive true false) (biasInnovation positive true false)

def biasRunCorrelation (weight s : ℝ) (positive : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  conditionalCovariance (fun _ => 1) (biasRunRaw weight (biasDccTarget s) positive)

def biasRunScale (weight : ℝ) : ℝ := Real.sqrt (1 - ((24/25) * weight)^2)

private theorem biasRunScale_pos {weight : ℝ} (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1) :
    0 < biasRunScale weight := by
  apply Real.sqrt_pos.2
  have h : (24/25 : ℝ)*weight ≤ 24/25 :=
    mul_le_of_le_one_right (by norm_num) hw₁
  have g := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24/25) hw₀) h 2
  norm_num at g
  linarith only [g]

private theorem biasRunScale_le_one (weight : ℝ) : biasRunScale weight ≤ 1 := by
  have h : 1 - ((24/25 : ℝ)*weight)^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  simpa only [biasRunScale,Real.sqrt_one] using Real.sqrt_le_sqrt h

private theorem biasRunScale_true : biasRunScale (7/24) = 24/25 := by
  unfold biasRunScale
  rw [show (1 : ℝ) - ((24/25)*(7/24))^2 = (24/25)^2 by norm_num,Real.sqrt_sq (by norm_num)]

private theorem biasRunScale_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    biasRunScale y ≤ biasRunScale x := by
  apply Real.sqrt_le_sqrt
  apply sub_le_sub_left
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hx)
    (mul_le_mul_of_nonneg_left hxy (by norm_num)) 2

theorem biasRunRaw_diagonal (weight s : ℝ) (positive : Bool) :
    biasRunRaw weight (biasDccTarget s) positive 0 0 = 1 - (24/25)*weight ∧
      biasRunRaw weight (biasDccTarget s) positive 1 1 = 1 + (24/25)*weight := by
  cases positive <;> constructor <;>
    norm_num [biasRunRaw,biasDccTarget,biasInnovation,biasSign,biasAmplitude,
      Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply] <;> ring

theorem biasRunRaw_diagonal_lower {weight : ℝ} (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1)
    (s : ℝ) (positive : Bool) (i : Fin 2) :
    (1/25 : ℝ) ≤ biasRunRaw weight (biasDccTarget s) positive i i := by
  obtain ⟨h0,h1⟩ := biasRunRaw_diagonal weight s positive
  fin_cases i
  · change (1/25 : ℝ) ≤ biasRunRaw weight (biasDccTarget s) positive 0 0
    rw [h0]
    linarith only [hw₁]
  · change (1/25 : ℝ) ≤ biasRunRaw weight (biasDccTarget s) positive 1 1
    rw [h1]
    linarith only [hw₀]

theorem biasRunCorrelation_cross {weight : ℝ} (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1)
    (s : ℝ) (positive : Bool) :
    biasRunCorrelation weight s positive 0 1 =
      ((1-weight)*s+weight*((7/25)*biasSign positive))/biasRunScale weight := by
  let Q := biasRunRaw weight (biasDccTarget s) positive
  have hXY := biasInnovation_cross positive true false
  have h01 : Q 0 1 = (1-weight)*s+weight*((7/25)*biasSign positive) := by
    simpa [Q,biasRunRaw,biasDccTarget,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]
      using congrArg (fun z : ℝ => (1-weight)*s+weight*z) hXY
  obtain ⟨h0,h1⟩ := biasRunRaw_diagonal weight s positive
  have hprod : Real.sqrt (Q 0 0)*Real.sqrt (Q 1 1) = biasRunScale weight := by
    have hq := (show (0 : ℝ) ≤ 1/25 by norm_num).trans
      (biasRunRaw_diagonal_lower hw₀ hw₁ s positive 0)
    change (0 : ℝ) ≤ Q 0 0 at hq
    change Q 0 0 = _ at h0
    change Q 1 1 = _ at h1
    rw [← Real.sqrt_mul hq,h0,h1,biasRunScale]
    congr 1
    ring
  change conditionalCovariance (fun _ => 1) Q 0 1 = _
  simp only [conditionalCovariance,diagonalScale,Matrix.mul_diagonal,Matrix.diagonal_mul]
  calc
    _ = Q 0 1/(Real.sqrt (Q 0 0)*Real.sqrt (Q 1 1)) := by
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ = _ := by rw [h01,hprod]

theorem biasRun_true_weight (positive : Bool) :
    biasRunCorrelation (7/24) (1/8) positive = biasDccCorrelation (1/8) positive true false := by
  have he : (1 : ℝ)-7/24 = 17/24 := by norm_num
  simp only [biasRunCorrelation,biasRunRaw,biasDccCorrelation,biasDccRaw,he]

/-- No shared weight fits both constant histories when the population
second moment is substituted for the true recursion target. -/
theorem biasRun_refit_uniform_gap {weight : ℝ} (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1) :
    ∃ positive : Bool, (1/2000 : ℝ) ≤
      |biasRunCorrelation weight (425/3208) positive 0 1 -
        biasDccCorrelation (1/8) positive true false 0 1| := by
  by_contra! hg
  have hT₀ : (0 : ℝ) ≤ 7/24 := by norm_num
  have hT₁ : (7/24 : ℝ) ≤ 1 := by norm_num
  have hpos := biasRunScale_pos hw₀ hw₁
  let A := (1-weight)*(425/3208)/biasRunScale weight
  let B := weight*(7/25)/biasRunScale weight
  let A₀ : ℝ := (17/24)*(1/8)/(24/25)
  let B₀ : ℝ := (7/24)*(7/25)/(24/25)
  have he (positive : Bool) :
      biasRunCorrelation weight (425/3208) positive 0 1 -
        biasDccCorrelation (1/8) positive true false 0 1 =
        (A+B*biasSign positive)-(A₀+B₀*biasSign positive) := by
    rw [← biasRun_true_weight,biasRunCorrelation_cross hw₀ hw₁,
      biasRunCorrelation_cross hT₀ hT₁,biasRunScale_true]
    dsimp [A,B,A₀,B₀]
    ring
  have hp' := hg true
  rw [he true] at hp'
  have hp := abs_lt.mp (show |(A+B)-(A₀+B₀)| < (1/2000 : ℝ) by simpa [biasSign] using hp')
  have hn' := hg false
  rw [he false] at hn'
  have hn := abs_lt.mp (show |(A-B)-(A₀-B₀)| < (1/2000 : ℝ) by
    simpa [biasSign,sub_eq_add_neg] using hn')
  by_cases hl : weight ≤ 7/24+1/200
  · have hA : (1-weight)*(425/3208) ≤ A := by
      dsimp [A]
      apply (le_div_iff₀ hpos).2
      exact mul_le_of_le_one_right (by positivity) (biasRunScale_le_one _)
    have hmargin : A₀ + 1/2000 ≤ (1-weight)*(425/3208) := by
      dsimp [A₀]
      linarith only [hl]
    linarith only [hp.2,hn.2,hA,hmargin]
  · have hl' : 7/24+1/200 < weight := lt_of_not_ge hl
    have hd : biasRunScale weight ≤ (24/25 : ℝ) := by
      rw [← biasRunScale_true]
      exact biasRunScale_antitone hT₀ (by linarith only [hl'])
    have hB : weight*(7/25)/(24/25) ≤ B :=
      div_le_div_of_nonneg_left (by positivity) hpos hd
    have hmargin : B₀ + 1/2000 ≤ weight*(7/25)/(24/25) := by
      dsimp [B₀]
      linarith only [hl']
    linarith only [hp.2,hn.1,hB,hmargin]

end
end PoetFormal.DCC
