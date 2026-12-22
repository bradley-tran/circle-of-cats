module

public import Cats.Solver

-- This project does not use Mathlib's copyright and license header.
set_option linter.style.header false

/-! # Reconstruction by one cyclic convolution

The C++ solution reverses the weights and pads both inputs with zeros.
The middle coefficients of their cyclic convolution are exactly the dot
products in `readWindow`. For the contest bounds the integer sums fit
below the transform modulus.
-/

@[expose] public section

namespace Cats

/-- Pad a block of colors with zeros and lift the colors to natural numbers. -/
def padded (len : ℕ) (f : ℕ → Color) (i : ℕ) : ℕ :=
  if i < len then (f i).val else 0

/-- Coefficient `t` of the length-`L` cyclic convolution modulo `M`. -/
def cyclic (L M : ℕ) (u v : ℕ → ℕ) (t : ℕ) : ℕ :=
  (∑ i ∈ Finset.range L, u i * v ((t + L - i) % L)) % M

/-- Use reversed weights and the first `2d - 1` samples, and read coefficient
`d - 1 + j`. The final cast reduces the result modulo three. -/
def middle (m L M : ℕ) (r a : Array Color) (j : ℕ) : Color :=
  (cyclic L M (padded (m + 1) (fun i ↦ entry r (m - i)))
    (padded (2 * m + 1) (entry a)) (m + j) : Color)

theorem middle_eq_readWindow {m j L M : ℕ} (hj : j ≤ m) (hL : 2 * m + 1 ≤ L)
    (hM : 4 * (m + 1) < M) (r a : Array Color) :
    middle m L M r a j = readWindow m r a j := by
  let f := fun i ↦ padded (m + 1) (fun k ↦ entry r (m - k)) i *
    padded (2 * m + 1) (entry a) ((m + j + L - i) % L)
  have cut : ∑ i ∈ Finset.range L, f i = ∑ i ∈ Finset.range (m + 1), f i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp only [f, padded, ite_eq_right hi, zero_mul]
  have reindex : ∑ i ∈ Finset.range (m + 1), f i =
      ∑ i ∈ Finset.range (m + 1), (entry r i).val * (entry a (i + j)).val := by
    rw [← Finset.sum_range_reflect f]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hw : (m + j + L - (m + 1 - 1 - i)) % L = i + j := by
      rw [show m + j + L - (m + 1 - 1 - i) = i + j + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    unfold f padded
    rw [hw, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [show m - (m + 1 - 1 - i) = i by omega]
  have bound : (∑ i ∈ Finset.range (m + 1), (entry r i).val * (entry a (i + j)).val) < M := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (m + 1), 4 := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul (Nat.le_of_lt_succ (ZMod.val_lt _))
          (Nat.le_of_lt_succ (ZMod.val_lt _))
      _ = 4 * (m + 1) := by simp [mul_comm]
      _ < M := hM
  unfold middle cyclic
  rw [cut, reindex, Nat.mod_eq_of_lt bound]
  simp [readWindow, Nat.cast_sum, Nat.cast_mul]

/-- For at most a million cats, modulus 998244353 and any sufficiently long
cyclic convolution recover the colors of the reference simulation. -/
theorem convolution_correct {m L : ℕ} (hn : m + 2 ≤ 10 ^ 6) (hL : 2 * m + 1 ≤ L)
    (v : State (m + 2)) (k : ℕ) (i : Fin (m + 2)) :
    middle m L 998244353 (weights m (k * (m + 2))) (samples v) (offset i) =
      after v (k + 1) i := by
  rw [middle_eq_readWindow (offset_le i) hL (by omega), readWindow_correct _ _ _ (offset_le i),
    after_eq_stream]

end Cats
