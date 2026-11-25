import PoetFormal.CantorSubsequence
import Mathlib.Data.Finset.Sort

/-! # Increasing integer extensions of finite time enumerations

Deleting observations does not preserve stationarity. Instead, extend the
ordered enumeration of the retained times to an increasing map on Z and
use the original stationary process at these times.
-/

namespace PoetFormal
noncomputable section

def extendFiniteTimes {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) (z : ℤ) : ℤ :=
  if z < 0 then f ⟨0, hn⟩ + z
  else if hi : z.toNat < n then f ⟨z.toNat, hi⟩
  else f ⟨n - 1, by omega⟩ + (z - (n - 1 : ℕ))

theorem extendFiniteTimes_apply {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) (i : Fin n) :
    extendFiniteTimes hn f (i : ℕ) = f i := by
  simp only [extendFiniteTimes, ite_eq_right (by omega : ¬ (i : ℕ) < (0 : ℤ)),
    Int.toNat_natCast, dite_eq_left i.isLt]

theorem extendFiniteTimes_strictMono {n : ℕ} (hn : 0 < n) {f : Fin n → ℤ}
    (hf : StrictMono f) : StrictMono (extendFiniteTimes hn f) := by
  intro a b hab
  have hfirst (i : Fin n) : f ⟨0, hn⟩ ≤ f i := hf.monotone (by exact Nat.zero_le _)
  have hlast (i : Fin n) : f i ≤ f ⟨n - 1, by omega⟩ := hf.monotone (by exact Nat.le_sub_one_of_lt i.isLt)
  by_cases ha : a < 0
  · by_cases hb : b < 0
    · simp only [extendFiniteTimes, ite_eq_left ha, ite_eq_left hb]
      omega
    · simp only [extendFiniteTimes, ite_eq_left ha, ite_eq_right hb]
      split_ifs with hi
      · have h := hfirst ⟨b.toNat, hi⟩
        omega
      · have h := hfirst ⟨n - 1, by omega⟩
        omega
  · have hb : ¬ b < 0 := by omega
    simp only [extendFiniteTimes, ite_eq_right ha, ite_eq_right hb]
    split_ifs with hai hbi hbi
    · exact hf (by change a.toNat < b.toNat; omega)
    · have h := hlast ⟨a.toNat, hai⟩
      omega
    · omega
    · omega

def finiteTimeEmbedding (s : Finset ℤ) : ℤ → ℤ :=
  if hs : 0 < s.card then extendFiniteTimes hs (s.orderEmbOfFin rfl) else id

theorem finiteTimeEmbedding_strictMono (s : Finset ℤ) : StrictMono (finiteTimeEmbedding s) := by
  unfold finiteTimeEmbedding
  split_ifs with hs
  · exact extendFiniteTimes_strictMono hs (s.orderEmbOfFin rfl).strictMono
  · exact strictMono_id

theorem finiteTimeEmbedding_apply (s : Finset ℤ) (i : Fin s.card) :
    finiteTimeEmbedding s (i : ℕ) = s.orderEmbOfFin rfl i := by
  have hs : 0 < s.card := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [finiteTimeEmbedding, dite_eq_left hs, extendFiniteTimes_apply]

theorem finiteTimeEmbedding_mem (s : Finset ℤ) (i : Fin s.card) :
    finiteTimeEmbedding s (i : ℕ) ∈ s := by
  rw [finiteTimeEmbedding_apply]
  exact s.orderEmbOfFin_mem rfl i

theorem finiteTimeEmbedding_image (s : Finset ℤ) :
    Finset.univ.image (fun i : Fin s.card => finiteTimeEmbedding s (i : ℕ)) = s := by
  simp_rw [finiteTimeEmbedding_apply]
  exact s.image_orderEmbOfFin_univ rfl

theorem finiteTimeEmbedding_sum {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (f : ℤ → M) :
    ∑ i : Fin s.card, f (finiteTimeEmbedding s (i : ℕ)) = ∑ z ∈ s, f z := by
  conv_rhs => rw [← finiteTimeEmbedding_image s]
  rw [Finset.sum_image]
  intro i _ j _ hij
  have h := (finiteTimeEmbedding_strictMono s).injective hij
  exact Fin.ext (by exact_mod_cast h)

theorem finiteTimeEmbedding_gap (s : Finset ℤ) (a : ℤ) (n : ℕ) :
    finiteTimeEmbedding s a + n ≤ finiteTimeEmbedding s (a + n) :=
  strictMono_int_gap (finiteTimeEmbedding_strictMono s) a n

end
end PoetFormal
