import PoetFormal.DCCRankOneSOFAR

/-! The first two estimation steps of the mixed factor model when there is
one observed score and the selected latent rank is one. -/

open scoped BigOperators Matrix

namespace PoetFormal.DCC

noncomputable section

variable {T N : ℕ}

def scalarFactorOLS (Y : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) (i : Fin N) : ℝ :=
  rankOneSofarCross Y x i/(T : ℝ)

def scalarFactorOLSResidual (Y : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) :
    Matrix (Fin T) (Fin N) ℝ :=
  Matrix.of (fun t i => Y t i-x t*scalarFactorOLS Y x i)

theorem scalarFactorOLSResidual_orthogonal (hT : 0 < T) (Y : Matrix (Fin T) (Fin N) ℝ)
    (x : Fin T → ℝ) (hx : rankOneScoreNormalized x) (i : Fin N) :
    (∑ t, x t*scalarFactorOLSResidual Y x t i) = 0 := by
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  unfold rankOneScoreNormalized at hx
  simp_rw [scalarFactorOLSResidual,Matrix.of_apply,
    show ∀ t : Fin T, x t*(Y t i-x t*scalarFactorOLS Y x i) =
      x t*Y t i-(x t)^2*scalarFactorOLS Y x i from fun t => by ring]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hx]
  unfold scalarFactorOLS rankOneSofarCross
  field_simp [hTr]
  ring

/-- The normalized one-factor OLS solution minimizes each residual
column's Euclidean energy, by an exact squared-loss decomposition. -/
theorem scalarFactorOLSResidual_energy_decomposition (hT : 0 < T)
    (Y : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) (hx : rankOneScoreNormalized x)
    (i : Fin N) (a : ℝ) :
    ∑ t, (Y t i-x t*a)^2 =
      (∑ t, (scalarFactorOLSResidual Y x t i)^2)+(T : ℝ)*(scalarFactorOLS Y x i-a)^2 := by
  let u (t : Fin T) := scalarFactorOLSResidual Y x t i
  let d := scalarFactorOLS Y x i-a
  have h (t : Fin T) : (Y t i-x t*a)^2 = (u t)^2+(2*d)*(x t*u t)+d^2*(x t)^2 := by
    unfold u d scalarFactorOLSResidual
    rw [Matrix.of_apply]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have ho : (∑ t, x t*u t) = 0 := scalarFactorOLSResidual_orthogonal hT Y x hx i
  have hNorm : (∑ t, (x t)^2) = T := hx
  rw [ho,hNorm,mul_zero,add_zero]
  change (∑ t, (u t)^2)+d^2*(T : ℝ) = (∑ t, (u t)^2)+(T : ℝ)*d^2
  ring

theorem scalarFactorOLS_error (hT : 0 < T) (Y : Matrix (Fin T) (Fin N) ℝ)
    (x e : Fin T → ℝ) (hx : rankOneScoreNormalized x) (i : Fin N) (a : ℝ)
    (hY : ∀ t, Y t i = x t*a+e t) :
    scalarFactorOLS Y x i-a = (∑ t, x t*e t)/(T : ℝ) := by
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  unfold scalarFactorOLS rankOneSofarCross
  simp_rw [hY,show ∀ t : Fin T, x t*(x t*a+e t) = (x t)^2*a+x t*e t from fun t => by ring]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,show (∑ t, (x t)^2) = (T : ℝ) from hx]
  field_simp [hTr]
  ring

/-- On a coordinate with no latent loading, the actual rank-one SOFAR
optimization drops the column when the penalty dominates its noise energy.
The sole remaining residual error is the exact error of the observed OLS fit. -/
theorem rankOneSofar_ols_residual_protected (hT : 0 < T)
    (Y : Matrix (Fin T) (Fin N) ℝ) (x e : Fin T → ℝ)
    (hx : rankOneScoreNormalized x) (i : Fin N) (a : ℝ)
    (hY : ∀ t, Y t i = x t*a+e t)
    {M η : ℝ} (hM : 0 ≤ M) (he : ∀ t, |e t| ≤ M) (hη : (T : ℝ)*M ≤ η)
    {b : Fin N → ℝ} {f : Fin T → ℝ}
    (hMin : IsRankOneSofarMin (scalarFactorOLSResidual Y x) η b f) :
    b i = 0 ∧
    ∀ t, scalarFactorOLSResidual Y x t i-f t*b i =
      e t-x t*((∑ j, x j*e j)/(T : ℝ)) := by
  have hT₀ : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
  have hη₀ := (mul_nonneg hT₀ hM).trans hη
  have hEnergy := scalarFactorOLSResidual_energy_decomposition hT Y x hx i a
  simp_rw [hY,add_sub_cancel_left] at hEnergy
  have hU : (∑ t, (scalarFactorOLSResidual Y x t i)^2) ≤ ∑ t, (e t)^2 := by
    linarith only [hEnergy,mul_nonneg hT₀ (sq_nonneg (scalarFactorOLS Y x i-a))]
  have he₂ : (∑ t, (e t)^2) ≤ (T : ℝ)*M^2 := by
    calc
      _ ≤ ∑ _ : Fin T, M^2 := Finset.sum_le_sum fun t _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (e t)) (he t) 2
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hRow : (T : ℝ)*∑ t, (scalarFactorOLSResidual Y x t i)^2 ≤ η^2 := by
    calc
      _ ≤ (T : ℝ)*((T : ℝ)*M^2) := mul_le_mul_of_nonneg_left (hU.trans he₂) hT₀
      _ = ((T : ℝ)*M)^2 := by ring
      _ ≤ η^2 := pow_le_pow_left₀ (mul_nonneg hT₀ hM) hη 2
  have hb := rankOneSofarMin_loading_eq_zero_of_energy hT hη₀ hMin i hRow
  refine ⟨hb, fun t => ?_⟩
  have hA := scalarFactorOLS_error hT Y x e hx i a hY
  rw [hb,mul_zero,sub_zero,← hA]
  simp only [scalarFactorOLSResidual,Matrix.of_apply,hY]
  ring

end
end PoetFormal.DCC
