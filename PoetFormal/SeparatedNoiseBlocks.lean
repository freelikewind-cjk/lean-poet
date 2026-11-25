import PoetFormal.NoiseBlockMixing

/-! # Concrete separated blocks inside the observed noise window -/
open MeasureTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section

def separatedNoiseTimes {b N T : ℕ} (offset : ℕ) (hwindow : 2 * N * b + offset ≤ T + b)
    (j : Fin N) (s : Fin b) : Fin T :=
  ⟨2 * j.val * b + offset + s.val, by
    have hj : j.val + 1 ≤ N := j.isLt
    have hs := s.isLt
    have hm := Nat.mul_le_mul_right b hj
    nlinarith⟩

theorem separatedNoiseTimes_injective {b N T : ℕ} (offset : ℕ)
    (hwindow : 2 * N * b + offset ≤ T + b) (j : Fin N) :
    Function.Injective (separatedNoiseTimes offset hwindow j) := by
  intro s t h
  apply Fin.ext
  have hh := congrArg Fin.val h
  dsimp only [separatedNoiseTimes] at hh
  omega

def separatedNoiseCut (b offset i : ℕ) : ℤ := (offset : ℤ) + 2 * (i : ℤ) * b - b

theorem separatedNoiseTimes_past {b N T : ℕ} (offset : ℕ)
    (hwindow : 2 * N * b + offset ≤ T + b) (i : ℕ) (j : Fin N) (hj : j.val < i)
    (s : Fin b) : (separatedNoiseTimes offset hwindow j s : ℤ) ≤ separatedNoiseCut b offset i := by
  have hji : 2 * (j.val : ℤ) + 1 ≤ 2 * (i : ℤ) - 1 := by omega
  have hm := mul_le_mul_of_nonneg_right hji (show (0 : ℤ) ≤ b by omega)
  have hs : (s.val : ℤ) ≤ b := by exact_mod_cast s.isLt.le
  simp only [separatedNoiseTimes, separatedNoiseCut, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [hm,hs]

theorem separatedNoiseTimes_future {b N T : ℕ} (offset : ℕ)
    (hwindow : 2 * N * b + offset ≤ T + b) (j : Fin N) (s : Fin b) :
    separatedNoiseCut b offset j.val + b ≤ (separatedNoiseTimes offset hwindow j s : ℤ) := by
  have hs : (0 : ℤ) ≤ s.val := by omega
  simp only [separatedNoiseTimes, separatedNoiseCut, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem separated_noise_blocks_source_tail (G : FixedFactorSource Ω E μ p T K S)
    {b N : ℕ} (hb : 0 < b) (offset : ℕ) (hwindow : 2 * N * b + offset ≤ T + b)
    {l x : ℝ} (hl : 0 < l) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | ((S.temporal + 1) * max (p : ℝ) T) * x ≤
      ‖∑ j, spatialNoiseBlock (G.residuals ω) (separatedNoiseTimes offset hwindow j)‖} ≤
      (b : ℝ) ^ 4 * S.M / min (p : ℝ) T +
      (((k.factorial : ℝ) / l ^ k) * p *
        Real.exp ((Real.exp l - 1) * (((N : ℝ) * b * S.N) / ((S.temporal + 1) * max (p : ℝ) T))) +
        4 * (p : ℝ) * ((N : ℝ) * p) ^ k * N * Real.exp (-S.c * (b : ℝ) ^ S.r)) / x ^ k := by
  have hN : N ≤ T := by
    by_cases hn : N = 0
    · simp [hn]
    · have hnpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hn
      nlinarith [Nat.mul_le_mul_left N hb, Nat.mul_le_mul_right b hnpos]
  exact G.spatial_noise_blocks_source_tail hb (separatedNoiseTimes offset hwindow)
    (separatedNoiseTimes_injective offset hwindow) hN (separatedNoiseCut b offset)
    (separatedNoiseTimes_past offset hwindow) (separatedNoiseTimes_future offset hwindow) hl hx hk

end FixedFactorSource
end
end PoetFormal
