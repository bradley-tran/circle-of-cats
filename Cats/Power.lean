module

public import Cats.Polynomial
public import Mathlib.Algebra.Polynomial.Expand

/-! # Ternary powering with coefficient arrays

A digit sends coefficient `i` to `3 * i + digit`. To reduce the resulting
array we visit the high entries in descending order. Each entry contributes
twice, even when both destinations coincide for two cats. Only entries
below the current degree are read again.
-/

@[expose] public section

namespace Cats
open Polynomial

/-- Read a coefficient, treating missing entries as zero. -/
def entry (a : Array Color) (i : ℕ) : Color := a[i]?.getD 0

/-- Subtract the coefficient of degree `j + d` at degrees `j + d - 1` and `j`. -/
def foldHigh (m j : ℕ) (a : Array Color) : Array Color :=
  let c := entry a (j + (m + 1))
  (a.modify (j + m) (· - c)).modify j (· - c)

/-- Eliminate `extra` high coefficients, leaving the remainder in the first `d` slots. -/
def reduce (m : ℕ) : ℕ → Array Color → Array Color
  | 0, a => a
  | j + 1, a => reduce m j (foldHigh m j a)

private theorem pack_modify {a : Array Color} {i len : ℕ} (hi : i < len)
    (hlen : len ≤ a.size) (c : Color) :
    pack len (entry (a.modify i (· - c))) = pack len (entry a) - monomial i c := by
  ext j
  rw [coeff_pack, coeff_sub, coeff_pack, ← C_mul_X_pow_eq_monomial, coeff_C_mul_X_pow]
  by_cases h : j = i
  · subst j
    simp [hi, entry, Array.getElem?_modify, Array.getElem?_eq_getElem (hi.trans_le hlen)]
  · simp [entry, Array.getElem?_modify, h, Ne.symm h]

private theorem foldHigh_mod (m j : ℕ) (a : Array Color) (h : j + (m + 1) < a.size) :
    pack (j + (m + 1)) (entry (foldHigh m j a)) %ₘ trinomial m =
      pack (j + (m + 1) + 1) (entry a) %ₘ trinomial m := by
  unfold foldHigh
  rw [pack_modify (by omega) (by simp only [Array.size_modify]; omega),
    pack_modify (by omega) (by omega)]
  apply modByMonic_eq_of_dvd_sub (trinomial_monic m)
  refine ⟨-monomial j (entry a (j + (m + 1))), ?_⟩
  unfold pack trinomial
  rw [Finset.sum_range_succ, mul_neg, add_mul, add_mul, one_mul, X_pow_mul_monomial,
    X_pow_mul_monomial]
  abel

theorem reduce_correct (m extra : ℕ) (a : Array Color) (h : extra + (m + 1) ≤ a.size) :
    pack (m + 1) (entry (reduce m extra a)) =
      pack (extra + (m + 1)) (entry a) %ₘ trinomial m := by
  induction extra generalizing a with
  | zero =>
    rw [reduce, zero_add, (modByMonic_eq_self_iff (trinomial_monic m)).mpr]
    rw [degree_trinomial]
    exact degree_pack_lt _ _
  | succ j ih =>
    rw [reduce, ih _ (by simp only [foldHigh, Array.size_modify]; omega),
      foldHigh_mod m j a (by omega), Nat.succ_add]

/-- Scatter a digit of the exponent into a fresh array of length `3d`. -/
def scatter (m digit : ℕ) (a : Array Color) : Array Color :=
  Array.ofFn fun i : Fin (3 * (m + 1)) ↦
    if i.val % 3 = digit then entry a (i.val / 3) else 0

theorem scatter_correct (m digit : ℕ) (hd : digit < 3) (a : Array Color) :
    pack (3 * (m + 1)) (entry (scatter m digit a)) =
      pack (m + 1) (entry a) ^ 3 * X ^ digit := by
  have hf : frobenius Color 3 = RingHom.id Color := Subsingleton.elim _ _
  rw [← map_frobenius_expand 3, hf, Polynomial.map_id]
  ext i
  rw [coeff_pack, coeff_mul_X_pow', coeff_expand (by decide : 0 < 3), coeff_pack]
  simp only [scatter, entry, Array.getElem?_ofFn]
  split_ifs <;> first | rfl | omega | rw [show (i - digit) / 3 = i / 3 by omega]; rfl

/-- Compute the weights for a jump of `N` talks by processing its base-3 digits
from most to least significant. Only the low `m + 1` entries are significant. -/
def weights (m N : ℕ) : Array Color :=
  if N = 0 then #[1]
  else reduce m (2 * (m + 1)) (scatter m (N % 3) (weights m (N / 3)))
termination_by N
decreasing_by omega

theorem weights_correct (m N : ℕ) :
    pack (m + 1) (entry (weights m N)) = X ^ N %ₘ trinomial m := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rw [weights]
    split
    · subst N
      rw [pow_zero, (modByMonic_eq_self_iff (trinomial_monic m)).mpr]
      · ext i
        cases i <;> simp [coeff_pack, entry, coeff_one]
      · rw [degree_one, degree_trinomial]
        exact_mod_cast Nat.zero_lt_succ m
    · rw [reduce_correct _ _ _ (by simp [scatter]; omega),
        show 2 * (m + 1) + (m + 1) = 3 * (m + 1) by omega,
        scatter_correct _ _ (by omega), ih (N / 3) (by omega)]
      apply modByMonic_eq_of_dvd_sub (trinomial_monic m)
      have he : (X : Color[X]) ^ N = (X ^ (N / 3)) ^ 3 * X ^ (N % 3) := by
        rw [← pow_mul, ← pow_add, show N / 3 * 3 + N % 3 = N by omega]
      rw [he, ← sub_mul]
      exact dvd_mul_of_dvd_left
        ((dvd_modByMonic_sub _ _).trans (sub_dvd_pow_sub_pow _ _ _)) _

end Cats
