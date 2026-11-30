import PoetFormal.DCCJointTransition

/-! A third coordinate distinguishes the true shock weight from every
choice using the biased residual target at the same forecast date. -/

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

private def terminalMixtureDiagonal (w x : ℝ) : ℝ := 1-w+w*x^2

private theorem terminalMixtureDiagonal_pos {w x : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hx : x ≠ 0) : 0 < terminalMixtureDiagonal w x := by
  unfold terminalMixtureDiagonal
  rcases hw.1.eq_or_lt with he | hp
  · rw [← he]
    norm_num
  · linarith only [show 0 ≤ 1-w from sub_nonneg.mpr hw.2, mul_pos hp (sq_pos_of_ne_zero hx)]

private def terminalAuxCross (w x : ℝ) : ℝ :=
  (w*((1/5 : ℝ)*x))/(Real.sqrt (terminalMixtureDiagonal w (1/5))*
    Real.sqrt (terminalMixtureDiagonal w x))

private def terminalPairCross (w s : ℝ) : ℝ :=
  ((1-w)*s+w*(7/25))/(Real.sqrt (terminalMixtureDiagonal w (1/5))*
    Real.sqrt (terminalMixtureDiagonal w (7/5)))

private theorem continuousOn_terminalMixtureRatio {α : Type*} [TopologicalSpace α] {K : Set α}
    (w x v : α → ℝ) (hw : Continuous w) (hx : Continuous x) (hv : Continuous v)
    (hW : ∀ p ∈ K, w p ∈ Icc (0 : ℝ) 1) (hX : ∀ p ∈ K, x p ≠ 0) :
    ContinuousOn (fun p => v p/(Real.sqrt (terminalMixtureDiagonal (w p) (1/5))*
      Real.sqrt (terminalMixtureDiagonal (w p) (x p)))) K := by
  have hD (g : α → ℝ) (hg : Continuous g) :
      Continuous (fun p => Real.sqrt (terminalMixtureDiagonal (w p) (g p))) := by
    apply Real.continuous_sqrt.comp
    unfold terminalMixtureDiagonal
    exact (continuous_const.sub hw).add (hw.mul (hg.pow 2))
  apply hv.continuousOn.div
    (((hD (fun _ => 1/5) continuous_const).mul (hD x hx)).continuousOn)
  intro p hp
  exact (mul_pos (Real.sqrt_pos.2 (terminalMixtureDiagonal_pos (hW p hp) (by norm_num)))
    (Real.sqrt_pos.2 (terminalMixtureDiagonal_pos (hW p hp) (hX p hp)))).ne'

private theorem terminalAuxCross_abs {w x : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    |terminalAuxCross w x| = terminalAuxCross w |x| := by
  unfold terminalAuxCross
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/5),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simp only [terminalMixtureDiagonal, sq_abs]

private theorem terminalAuxCross_div_normalization {w x : ℝ} (hw : 0 < w) :
    terminalAuxCross w x = ((1/5 : ℝ)*x)/
      (Real.sqrt ((1-w)/w+(1/5 : ℝ)^2)*Real.sqrt ((1-w)/w+x^2)) := by
  have hDiag (z : ℝ) : terminalMixtureDiagonal w z = w*((1-w)/w+z^2) := by
    unfold terminalMixtureDiagonal
    field_simp
  unfold terminalAuxCross
  rw [hDiag, hDiag, Real.sqrt_mul hw.le, Real.sqrt_mul hw.le]
  rw [show (Real.sqrt w*Real.sqrt ((1-w)/w+(1/5 : ℝ)^2))*
      (Real.sqrt w*Real.sqrt ((1-w)/w+x^2)) =
      (Real.sqrt w)^2 * (Real.sqrt ((1-w)/w+(1/5 : ℝ)^2)*Real.sqrt ((1-w)/w+x^2)) by ring,
    Real.sq_sqrt hw.le]
  exact mul_div_mul_left _ _ hw.ne'

private theorem terminalAuxCross_strictMono {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun w => terminalAuxCross w x) (Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  change terminalAuxCross u x < terminalAuxCross v x
  rcases hu.1.eq_or_lt with hU | hU
  · rw [← hU]
    have hV : 0 < v := hu.1.trans_lt huv
    unfold terminalAuxCross
    rw [zero_mul,zero_div]
    exact div_pos (by positivity) (mul_pos
      (Real.sqrt_pos.2 (terminalMixtureDiagonal_pos hv (by norm_num)))
      (Real.sqrt_pos.2 (terminalMixtureDiagonal_pos hv hx.ne')))
  · have hV : 0 < v := hU.trans huv
    rw [terminalAuxCross_div_normalization hU, terminalAuxCross_div_normalization hV]
    have hR : (1-v)/v < (1-u)/u := by
      have h := one_div_lt_one_div_of_lt hU huv
      rw [sub_div,sub_div,div_self hU.ne',div_self hV.ne']
      linarith
    have hq : 0 ≤ (1-v)/v := div_nonneg (sub_nonneg.mpr hv.2) hV.le
    have hPos (z : ℝ) (hz : z ≠ 0) : 0 < Real.sqrt ((1-v)/v+z^2) :=
      Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos hq (sq_pos_of_ne_zero hz))
    have hInc (z : ℝ) : Real.sqrt ((1-v)/v+z^2) < Real.sqrt ((1-u)/u+z^2) :=
      Real.sqrt_lt_sqrt (by positivity) (add_lt_add_left hR _)
    apply div_lt_div_of_pos_left (by positivity) (mul_pos (hPos _ (by norm_num)) (hPos _ hx.ne'))
    exact mul_lt_mul_of_pos_of_nonneg (hInc (1/5)).le (hInc x)
      (hPos _ (by norm_num)) ((hPos _ hx.ne').le.trans (hInc x).le)

private theorem terminalAuxCross_injective {u v x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hx : x ≠ 0)
    (he : terminalAuxCross u x = terminalAuxCross v x) : u = v := by
  apply (terminalAuxCross_strictMono (abs_pos.2 hx)).injOn hu hv
  change terminalAuxCross u |x| = terminalAuxCross v |x|
  rw [← terminalAuxCross_abs hu, ← terminalAuxCross_abs hv, he]

private def terminalEntryGap (w x : ℝ) : ℝ :=
  max |terminalPairCross w (425/3208)-terminalPairCross (7/24) (1/8)|
    |terminalAuxCross w x-terminalAuxCross (7/24) x|

private theorem terminalEntryGap_pos {w x : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hx : x ≠ 0) :
    0 < terminalEntryGap w x := by
  by_contra! he
  have hEntries := max_le_iff.mp he
  have hAux : terminalAuxCross w x = terminalAuxCross (7/24) x := by
    exact sub_eq_zero.mp (abs_eq_zero.mp (hEntries.2.antisymm (abs_nonneg _)))
  have hWeight := terminalAuxCross_injective hw (by constructor <;> norm_num) hx hAux
  have hPair := hEntries.1
  rw [hWeight] at hPair
  have hPos : 0 < terminalPairCross (7/24) (425/3208)-terminalPairCross (7/24) (1/8) := by
    unfold terminalPairCross
    exact sub_pos.mpr (div_lt_div_of_pos_right (by norm_num)
      (mul_pos (Real.sqrt_pos.2 (terminalMixtureDiagonal_pos (by constructor <;> norm_num) (by norm_num)))
        (Real.sqrt_pos.2 (terminalMixtureDiagonal_pos (by constructor <;> norm_num) (by norm_num)))))
  exact (not_le_of_gt ((abs_pos.2 hPos.ne'))) hPair

/-- The three-coordinate idealized raw DCC matrix. The target differs
only in the off-diagonal entry of the original two coordinates. -/
def biasTerminalThreeRaw (w s x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let z : Fin 3 → ℝ := ![1/5,7/5,x]
  (1-w) • !![1,s,0; s,1,0; 0,0,1] + w • Matrix.vecMulVec z z

private theorem terminalThree_normalize_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    conditionalCovariance (fun _ => 1) Q i j =
      Q i j / (Real.sqrt (Q i i)*Real.sqrt (Q j j)) := by
  simp only [conditionalCovariance, diagonalScale, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
  ring

private theorem terminalThree_pair (w s x : ℝ) :
    conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw w s x) 0 1 = terminalPairCross w s := by
  rw [terminalThree_normalize_apply]
  change ((1-w)*s+w*((1/5)*(7/5))) /
    (Real.sqrt ((1-w)*1+w*((1/5)*(1/5)))*Real.sqrt ((1-w)*1+w*((7/5)*(7/5)))) = _
  norm_num [terminalPairCross, terminalMixtureDiagonal, pow_two]

private theorem terminalThree_aux (w s x : ℝ) :
    conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw w s x) 0 2 = terminalAuxCross w x := by
  rw [terminalThree_normalize_apply]
  change ((1-w)*0+w*((1/5)*x)) /
    (Real.sqrt ((1-w)*1+w*((1/5)*(1/5)))*Real.sqrt ((1-w)*1+w*(x*x))) = _
  norm_num [terminalMixtureDiagonal, terminalAuxCross, pow_two]

/-- Uniform separation at a single date, for all normalized lag weights,
when the three coordinates share the same given one-lag shock. -/
theorem biasTerminalThreeCoordinate_separation {c R : ℝ} (hc : 0 < c) (hR : c ≤ R) :
    ∃ η > (0 : ℝ), ∀ w ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, c ≤ |x| → |x| ≤ R →
      η ≤ ‖conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw w (425/3208) x) -
        conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x)‖ := by
  let K := Icc (0 : ℝ) 1 ×ˢ (Icc (-R) (-c) ∪ Icc c R)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
  have hN : K.Nonempty := ⟨(0,c), by exact ⟨⟨le_rfl,by norm_num⟩,Or.inr ⟨le_rfl,hR⟩⟩⟩
  have hx (p : ℝ × ℝ) (hp : p ∈ K) : p.2 ≠ 0 := by
    intro he
    rcases hp.2 with hl | hr
    · linarith only [hl.2,he,hc]
    · linarith only [hr.1,he,hc]
  have hw (p : ℝ × ℝ) (hp : p ∈ K) : p.1 ∈ Icc (0 : ℝ) 1 := hp.1
  have hb (p : ℝ × ℝ) (_ : p ∈ K) : (7/24 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hg : ContinuousOn (fun p : ℝ × ℝ => terminalEntryGap p.1 p.2) K := by
    unfold terminalEntryGap
    apply ContinuousOn.sup
    · apply ContinuousOn.abs
      apply ContinuousOn.sub _ continuousOn_const
      exact continuousOn_terminalMixtureRatio Prod.fst (fun _ => 7/5) _ continuous_fst continuous_const
        (((continuous_const.sub continuous_fst).mul continuous_const).add (continuous_fst.mul continuous_const))
        hw (by norm_num)
    · apply ContinuousOn.abs
      apply ContinuousOn.sub
      · exact continuousOn_terminalMixtureRatio Prod.fst Prod.snd _ continuous_fst continuous_snd
          (continuous_fst.mul (continuous_const.mul continuous_snd)) hw hx
      · exact continuousOn_terminalMixtureRatio (fun _ => 7/24) Prod.snd _ continuous_const continuous_snd
          (continuous_const.mul (continuous_const.mul continuous_snd)) hb hx
  obtain ⟨p,hp,hMin⟩ := hK.exists_isMinOn hN hg
  refine ⟨terminalEntryGap p.1 p.2,terminalEntryGap_pos (hw p hp) (hx p hp),?_⟩
  intro w hw x hLow hHigh
  have hm : (w,x) ∈ K := by
    refine ⟨hw,?_⟩
    by_cases h : 0 ≤ x
    · exact Or.inr ⟨by simpa only [abs_of_nonneg h] using hLow, by simpa only [abs_of_nonneg h] using hHigh⟩
    · have hl : x ≤ 0 := le_of_not_ge h
      rw [abs_of_nonpos hl] at hLow hHigh
      exact Or.inl ⟨by linarith,by linarith⟩
  refine (hMin hm).trans (max_le ?_ ?_)
  · have h := matrix_entry_abs_le_operator_norm
      (conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw w (425/3208) x) -
        conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x)) 0 1
    rwa [Matrix.sub_apply, terminalThree_pair, terminalThree_pair] at h
  · have h := matrix_entry_abs_le_operator_norm
      (conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw w (425/3208) x) -
        conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x)) 0 2
    rwa [Matrix.sub_apply, terminalThree_aux, terminalThree_aux] at h

/-- The date-zero identity initialization can attenuate only the
protected pair target entry. Its diagonal and auxiliary cross entries
are already those of the limiting target. -/
def biasTerminalThreeRawWithInit (w s x init : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  biasTerminalThreeRaw w s x + init • !![0,-s,0; -s,0,0; 0,0,0]

private def terminalInitPairCross (w init : ℝ) : ℝ :=
  ((1-w-init)*(425/3208)+w*(7/25))/(Real.sqrt (terminalMixtureDiagonal w (1/5))*
    Real.sqrt (terminalMixtureDiagonal w (7/5)))

private theorem terminalThreeWithInit_pair (w x init : ℝ) :
    conditionalCovariance (fun _ => 1) (biasTerminalThreeRawWithInit w (425/3208) x init) 0 1 =
      terminalInitPairCross w init := by
  rw [terminalThree_normalize_apply]
  change ((1-w)*(425/3208)+w*((1/5)*(7/5))+init*(-(425/3208))) /
    (Real.sqrt ((1-w)*1+w*((1/5)*(1/5))+init*0)*
      Real.sqrt ((1-w)*1+w*((7/5)*(7/5))+init*0)) = _
  norm_num [terminalInitPairCross,terminalMixtureDiagonal,pow_two]
  ring

private theorem terminalThreeWithInit_aux (w x init : ℝ) :
    conditionalCovariance (fun _ => 1) (biasTerminalThreeRawWithInit w (425/3208) x init) 0 2 =
      terminalAuxCross w x := by
  rw [terminalThree_normalize_apply]
  change ((1-w)*0+w*((1/5)*x)+init*0) /
    (Real.sqrt ((1-w)*1+w*((1/5)*(1/5))+init*0)*
      Real.sqrt ((1-w)*1+w*(x*x)+init*0)) = _
  norm_num [terminalAuxCross,terminalMixtureDiagonal,pow_two]

private def terminalInitEntryGap (w init x : ℝ) : ℝ :=
  max |terminalInitPairCross w init-terminalPairCross (7/24) (1/8)|
      |terminalAuxCross w x-terminalAuxCross (7/24) x| + w*init

private theorem terminalInitEntryGap_pos {w init x : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (hi : 0 ≤ init) (hx : x ≠ 0) : 0 < terminalInitEntryGap w init x := by
  by_contra! he
  unfold terminalInitEntryGap at he
  have hA := abs_nonneg (terminalAuxCross w x-terminalAuxCross (7/24) x)
  have hMax := le_max_right |terminalInitPairCross w init-terminalPairCross (7/24) (1/8)|
    |terminalAuxCross w x-terminalAuxCross (7/24) x|
  have hAux : terminalAuxCross w x = terminalAuxCross (7/24) x := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (by linarith only [he,hMax,mul_nonneg hw.1 hi]) hA
  have hwEq := terminalAuxCross_injective hw (by constructor <;> norm_num) hx hAux
  have hInit : init = 0 := by
    have hProd : w*init ≤ 0 := by linarith only [he,hMax.trans' hA]
    rw [hwEq] at hProd
    linarith only [hProd,hi]
  have hOld := terminalEntryGap_pos hw hx
  exact (not_le_of_gt hOld) (by
    simpa only [hInit,terminalEntryGap,terminalInitPairCross,terminalPairCross,sub_zero,mul_zero,add_zero]
      using he)

/-- At the limit a positive initialization weight and a positive
terminal shock weight are incompatible. Uniform separation survives
when their product is small, including near unit persistence. -/
theorem biasTerminalThreeCoordinate_initialized_separation {c R : ℝ} (hc : 0 < c) (hR : c ≤ R) :
    ∃ η > (0 : ℝ), ∀ w ∈ Icc (0 : ℝ) 1, ∀ init ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      c ≤ |x| → |x| ≤ R →
      η ≤ ‖conditionalCovariance (fun _ => 1) (biasTerminalThreeRawWithInit w (425/3208) x init) -
        conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x)‖ + w*init := by
  let K := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-R) (-c) ∪ Icc c R))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))
  have hN : K.Nonempty := ⟨(0,0,c),⟨⟨le_rfl,by norm_num⟩,⟨le_rfl,by norm_num⟩,Or.inr ⟨le_rfl,hR⟩⟩⟩
  let W (p : ℝ × ℝ × ℝ) := p.1
  let I (p : ℝ × ℝ × ℝ) := p.2.1
  let X (p : ℝ × ℝ × ℝ) := p.2.2
  have hW : Continuous W := continuous_fst
  have hI : Continuous I := continuous_fst.comp continuous_snd
  have hX : Continuous X := continuous_snd.comp continuous_snd
  have hW' (p : ℝ × ℝ × ℝ) (hp : p ∈ K) : W p ∈ Icc (0 : ℝ) 1 := hp.1
  have hX' (p : ℝ × ℝ × ℝ) (hp : p ∈ K) : X p ≠ 0 := by
    change p.2.2 ≠ 0
    intro he
    rcases hp.2.2 with hl | hr
    · linarith only [hl.2,he,hc]
    · linarith only [hr.1,he,hc]
  have hb (p : ℝ × ℝ × ℝ) (_ : p ∈ K) : (7/24 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hPair : ContinuousOn (fun p => terminalInitPairCross (W p) (I p)) K :=
    continuousOn_terminalMixtureRatio W (fun _ => 7/5) _ hW continuous_const
      ((((continuous_const.sub hW).sub hI).mul continuous_const).add (hW.mul continuous_const))
      hW' (by norm_num)
  have hAux : ContinuousOn (fun p => terminalAuxCross (W p) (X p)) K :=
    continuousOn_terminalMixtureRatio W X _ hW hX (hW.mul (continuous_const.mul hX)) hW' hX'
  have hTrue : ContinuousOn (fun p => terminalAuxCross (7/24) (X p)) K :=
    continuousOn_terminalMixtureRatio (fun _ => 7/24) X _ continuous_const hX
      (continuous_const.mul (continuous_const.mul hX)) hb hX'
  have hG : ContinuousOn (fun p => terminalInitEntryGap (W p) (I p) (X p)) K := by
    unfold terminalInitEntryGap
    exact (((hPair.sub continuousOn_const).abs).sup ((hAux.sub hTrue).abs)).add
      ((hW.mul hI).continuousOn)
  obtain ⟨p,hp,hMin⟩ := hK.exists_isMinOn hN hG
  refine ⟨terminalInitEntryGap (W p) (I p) (X p),terminalInitEntryGap_pos hp.1 hp.2.1.1 (hX' p hp),?_⟩
  intro w hw init hi x hLow hHigh
  have hm : (w,init,x) ∈ K := by
    refine ⟨hw,hi,?_⟩
    by_cases h : 0 ≤ x
    · exact Or.inr ⟨by simpa only [abs_of_nonneg h] using hLow,by simpa only [abs_of_nonneg h] using hHigh⟩
    · rw [abs_of_nonpos (le_of_not_ge h)] at hLow hHigh
      exact Or.inl ⟨by linarith,by linarith⟩
  refine (hMin hm).trans (add_le_add (max_le ?_ ?_) le_rfl)
  · have h := matrix_entry_abs_le_operator_norm
      (conditionalCovariance (fun _ => 1) (biasTerminalThreeRawWithInit w (425/3208) x init) -
        conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x)) 0 1
    rwa [Matrix.sub_apply,terminalThreeWithInit_pair,terminalThree_pair] at h
  · have h := matrix_entry_abs_le_operator_norm
      (conditionalCovariance (fun _ => 1) (biasTerminalThreeRawWithInit w (425/3208) x init) -
        conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x)) 0 2
    rwa [Matrix.sub_apply,terminalThreeWithInit_aux,terminalThree_aux] at h

/-- Select the original pair and one auxiliary coordinate from the full
process. -/
def biasTerminalThreeIndex {d : ℕ} (i : Fin d) (j : Fin 3) : Fin 2 ⊕ Fin d :=
  if j.val = 0 then Sum.inl 0 else if j.val = 1 then Sum.inl 1 else Sum.inr i

theorem biasTerminalThreeTrueRaw_submatrix {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (fullBiasRawState (true,true,false) v).submatrix (biasTerminalThreeIndex i) (biasTerminalThreeIndex i) =
      biasTerminalThreeRaw (7/24) (1/8) (v i) := by
  let p : (Fin 2 ⊕ Fin d) → ℝ := Sum.elim (biasInnovation true true false) v
  let ix := biasTerminalThreeIndex i
  have hTarget : (fullBiasTarget d).submatrix ix ix = !![1,(1/8 : ℝ),0; 1/8,1,0; 0,0,1] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [ix,biasTerminalThreeIndex,fullBiasTarget,biasDccTarget,Matrix.submatrix_apply]
  have hShock : p ∘ ix = ![1/5,7/5,v i] := by
    funext j
    fin_cases j <;> norm_num [p,ix,biasTerminalThreeIndex,biasInnovation,biasAmplitude,biasSign]
  have hOuter : (Matrix.vecMulVec p p).submatrix ix ix = Matrix.vecMulVec (p ∘ ix) (p ∘ ix) := by
    ext j k
    rfl
  change ((17/24 : ℝ) • fullBiasTarget d + (7/24 : ℝ) • Matrix.vecMulVec p p).submatrix ix ix = _
  simp only [Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_smul, Pi.smul_apply]
  rw [hTarget,hOuter,hShock]
  unfold biasTerminalThreeRaw
  norm_num

/-- Within the actual full-dimensional transition the uniformly
separated ideal target comparison has a positive conditional probability.
The selected one-lag weight may use the complete new innovation. -/
theorem biasTerminalThreeCoordinate_ideal_risk :
    ∃ η > (0 : ℝ), ∀ (d : ℕ) (last : BiasInnovationSeed) (v : Fin d → ℝ) (i : Fin d),
      |v i| ≤ fullBiasStateRadius →
      ∀ select : BiasInnovationSeed → SignState (d+1) → ℝ,
      (∀ s ξ, select s ξ ∈ Icc (0 : ℝ) 1) →
      (1/16 : ℝ) ≤ (fullBiasTransitionLaw d last).real {u |
        let x := (fullBiasAdvance (last,v) u.1 u.2).2 i
        let ix := biasTerminalThreeIndex i
        η ≤ ‖conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (select u.1 u.2) (425/3208) x) -
          conditionalCovariance (fun _ => 1)
            ((fullBiasRawState u.1 (fullBiasAdvance (last,v) u.1 u.2).2).submatrix ix ix)‖} := by
  let R := fullBiasStateRadius
  let c := fullBiasAuxShockFloor R
  have hR : (1 : ℝ) ≤ R := by
    unfold R fullBiasStateRadius
    exact le_add_of_nonneg_right (by positivity)
  have hc : c ≤ 1 := by
    unfold c fullBiasAuxShockFloor
    apply (div_le_one (by positivity)).2
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg R])
  obtain ⟨η,hη,hSep⟩ := biasTerminalThreeCoordinate_separation (fullBiasAuxShockFloor_pos R) (hc.trans hR)
  refine ⟨η,hη,?_⟩
  intro d last v i hV select hSelect
  let μ := fullBiasTransitionLaw d last
  let H : Set (BiasInnovationSeed × SignState (d+1)) := {u |
    u.1 = (true,true,false) ∧ c ≤ |fullBiasShockDraw last v u.1 u.2 (Sum.inr i)|}
  have hH : MeasurableSet H := H.to_countable.measurableSet
  have hLaw := fullBiasTransitionLaw_integral (d := d) last
    (fun s ξ => H.indicator (1 : BiasInnovationSeed × SignState (d+1) → ℝ) (s,ξ))
  change (∫ u, H.indicator (1 : BiasInnovationSeed × SignState (d+1) → ℝ) u ∂μ) = _ at hLaw
  rw [MeasureTheory.integral_indicator_one hH] at hLaw
  have hMass : (1/16 : ℝ) ≤ μ.real H := by
    rw [hLaw]
    simpa only [H, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
      fullBiasTransition_terminal_configuration last v i hV
  refine hMass.trans (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _))
  intro u hu
  rcases hu with ⟨hu, hFloor⟩
  change η ≤ ‖conditionalCovariance (fun _ => 1)
    (biasTerminalThreeRaw (select u.1 u.2) (425/3208) ((fullBiasAdvance (last,v) u.1 u.2).2 i)) -
    conditionalCovariance (fun _ => 1)
      ((fullBiasRawState u.1 (fullBiasAdvance (last,v) u.1 u.2).2).submatrix
        (biasTerminalThreeIndex i) (biasTerminalThreeIndex i))‖
  rw [show u.1 = (true,true,false) from hu, biasTerminalThreeTrueRaw_submatrix]
  have hBound := fullBiasAdvance_bounded (last,v) (true,true,false) u.2 i
  have hFloor' : c ≤ |(fullBiasAdvance (last,v) (true,true,false) u.2).2 i| := by
    rw [hu] at hFloor
    exact hFloor
  exact hSep (select (true,true,false) u.2) (hSelect _ _) _ hFloor' hBound

/-- Over a run of nearly constant shock outer products, DCC is close to
the target-shock mixture with its actual cumulative shock weight and
the surviving contribution of the pre-run state. -/
theorem rawState_run_approx_mixture_initial {p : ℕ} (d : DCCInputs p)
    (S B : Matrix (Fin p) (Fin p) ℝ)
    (z : Fin p → ℝ) (start len : ℕ)
    (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (hAB : d.a+d.b ≤ 1) (hB : d.b < 1)
    {εS εZ : ℝ} (hS : ‖d.target-S‖ ≤ εS) (hZ₀ : 0 ≤ εZ)
    (hZ : ∀ j < len, ‖Matrix.vecMulVec (d.shock (start+j)) (d.shock (start+j)) -
      Matrix.vecMulVec z z‖ ≤ εZ) :
    let w := d.a/(1-d.b)*(1-d.b^len)
    ‖rawState d (start+len) - ((1-w) • S + w • Matrix.vecMulVec z z + d.b^len • B)‖ ≤
      d.b^len*‖rawState d start-(S+B)‖ + (1-d.b^len)*(εS+εZ) := by
  let u (j : ℕ) := d.a/(1-d.b)*(1-d.b^j)
  let P := Matrix.vecMulVec z z
  let W (j : ℕ) := (1-u j) • S + u j • P + d.b^j • B
  have hε : 0 ≤ εS := (norm_nonneg _).trans hS
  have hBase : W 0 = S+B := by simp [W,u]
  have hUP (j : ℕ) : u (j+1) = d.a+d.b*u j := by
    unfold u
    rw [pow_succ]
    field_simp [sub_ne_zero.mpr hB.ne']
    ring
  have hRef (j : ℕ) : W (j+1) = (1-d.a-d.b) • S + d.a • P + d.b • W j := by
    ext i k
    simp only [W, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hUP,pow_succ]
    ring
  change ‖rawState d (start+len)-W len‖ ≤ _
  induction len with
  | zero => simp [hBase]
  | succ len ih =>
    have hZ' := hZ len (Nat.lt_succ_self len)
    have hIH := ih (fun j hj => hZ j (hj.trans (Nat.lt_succ_self len)))
    have hd : 0 ≤ 1-d.a-d.b := by linarith only [hAB]
    have hEq : rawState d (start+(len+1))-W (len+1) =
        (1-d.a-d.b) • (d.target-S) +
        d.a • (Matrix.vecMulVec (d.shock (start+len)) (d.shock (start+len))-P) +
        d.b • (rawState d (start+len)-W len) := by
      rw [← Nat.add_assoc, rawState, hRef]
      ext i k
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hEq]
    let X := (1-d.a-d.b) • (d.target-S)
    let Y := d.a • (Matrix.vecMulVec (d.shock (start+len)) (d.shock (start+len))-P)
    let Z := d.b • (rawState d (start+len)-W len)
    have hNorm := (norm_add_le (X+Y) Z).trans (add_le_add (norm_add_le X Y) le_rfl)
    dsimp only [X,Y,Z] at hNorm
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg ha, abs_of_nonneg hd] at hNorm
    refine hNorm.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS hd)
      (mul_le_mul_of_nonneg_left hZ' ha)) (mul_le_mul_of_nonneg_left hIH hb)).trans ?_)
    rw [pow_succ]
    nlinarith only [mul_nonneg hε ha, mul_nonneg hZ₀ hd]

theorem rawState_run_approx_mixture {p : ℕ} (d : DCCInputs p) (S : Matrix (Fin p) (Fin p) ℝ)
    (z : Fin p → ℝ) (start len : ℕ)
    (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (hAB : d.a+d.b ≤ 1) (hB : d.b < 1)
    {εS εZ : ℝ} (hS : ‖d.target-S‖ ≤ εS) (hZ₀ : 0 ≤ εZ)
    (hZ : ∀ j < len, ‖Matrix.vecMulVec (d.shock (start+j)) (d.shock (start+j)) -
      Matrix.vecMulVec z z‖ ≤ εZ) :
    let w := d.a/(1-d.b)*(1-d.b^len)
    ‖rawState d (start+len) - ((1-w) • S + w • Matrix.vecMulVec z z)‖ ≤
      d.b^len*‖rawState d start-S‖ + (1-d.b^len)*(εS+εZ) := by
  simpa only [smul_zero,add_zero] using rawState_run_approx_mixture_initial
    d S 0 z start len ha hb hAB hB hS hZ₀ hZ

/-- A fixed run cannot simultaneously carry appreciable shock weight
and appreciable date-zero initialization weight, uniformly over all
stationary DCC coefficients. -/
theorem terminalRun_weight_mul_initialization_le {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hAB : a+b ≤ 1) (hB : b < 1)
    (len n : ℕ) :
    (a/(1-b)*(1-b^len))*b^n ≤ (len : ℝ)/((n : ℝ)+1) := by
  have hGeom (k : ℕ) : (1-b)*(∑ j ∈ Finset.range k, b^j) = 1-b^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
  have hWeight : (a/(1-b)*(1-b^len)) = a*(∑ j ∈ Finset.range len, b^j) := by
    rw [← hGeom]
    field_simp
  have hBound : ∑ j ∈ Finset.range len, b^j ≤ (len : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range len, (1 : ℝ) := Finset.sum_le_sum fun j _ => pow_le_one₀ hb hB.le
      _ = _ := by simp
  have hAvg : ((n : ℝ)+1)*b^n ≤ ∑ j ∈ Finset.range (n+1), b^j := by
    calc
      _ = ∑ _ ∈ Finset.range (n+1), b^n := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one hb hB.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hAge : (1-b)*b^n ≤ 1/((n : ℝ)+1) := by
    have h := mul_le_mul_of_nonneg_left hAvg (sub_nonneg.mpr hB.le)
    rw [hGeom] at h
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [h,pow_nonneg hb (n+1)]
  rw [hWeight]
  calc
    _ ≤ (a*(len : ℝ))*b^n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBound ha) (pow_nonneg hb _)
    _ ≤ ((1-b)*(len : ℝ))*b^n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hAB]) (Nat.cast_nonneg _)) (pow_nonneg hb _)
    _ = (len : ℝ)*((1-b)*b^n) := by ring
    _ ≤ _ := by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hAge (Nat.cast_nonneg len)

/-- A fixed terminal run separates the initialized reference matrices
for all legal fitted coefficients once the sample is sufficiently long. -/
theorem biasTerminalThreeCoordinate_initialized_late_risk {c R : ℝ} (hc : 0 < c) (hR : c ≤ R) :
    ∃ η > (0 : ℝ), ∀ len : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a+b ≤ 1 → b < 1 →
      ∀ x : ℝ, c ≤ |x| → |x| ≤ R →
      η ≤ ‖conditionalCovariance (fun _ => 1)
        (biasTerminalThreeRawWithInit (a/(1-b)*(1-b^len)) (425/3208) x (b^n)) -
        conditionalCovariance (fun _ => 1) (biasTerminalThreeRaw (7/24) (1/8) x)‖ := by
  obtain ⟨η,hη,hSep⟩ := biasTerminalThreeCoordinate_initialized_separation hc hR
  refine ⟨η/2,half_pos hη,?_⟩
  intro len
  have hLim := tendsto_const_div_atTop_nhds_zero_nat (len : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℕ),hLim.eventually (gt_mem_nhds (half_pos hη))] with n hn₀ hn
  intro a b ha hb hAB hB x hLow hHigh
  have hQ₀ : 0 ≤ a/(1-b) := div_nonneg ha (sub_nonneg.mpr hB.le)
  have hQ₁ : a/(1-b) ≤ 1 := (div_le_one (sub_pos.mpr hB)).2 (by linarith only [hAB])
  have hU₀ : 0 ≤ 1-b^len := sub_nonneg.mpr (pow_le_one₀ hb hB.le)
  have hU₁ : 1-b^len ≤ 1 := sub_le_self _ (pow_nonneg hb _)
  have hw : a/(1-b)*(1-b^len) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hQ₀ hU₀, (mul_le_mul hQ₁ hU₁ hU₀ (by norm_num)).trans_eq (by norm_num)⟩
  have hBₙ : b^n ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hb _,pow_le_one₀ hb hB.le⟩
  have h := hSep _ hw _ hBₙ x hLow hHigh
  have hProd := terminalRun_weight_mul_initialization_le ha hb hAB hB len n
  have hRatio : (len : ℝ)/((n : ℝ)+1) ≤ (len : ℝ)/(n : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn₀) (by linarith)
  change (len : ℝ)/(n : ℝ) < η/2 at hn
  linarith only [h,hProd,hRatio,hn]

end
end PoetFormal.DCC
