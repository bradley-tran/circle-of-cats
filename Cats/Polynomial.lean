module

public import Cats.Basic
public import Mathlib.Algebra.Polynomial.Div

/-! # Jumping along a recurrence

A polynomial acts on a sequence by a weighted sum of shifts. The recurrence
kills every multiple of the trinomial, so reducing a power of X preserves its
action. Only the first `m + 1` coefficients of the remainder are needed.
-/

@[expose] public section

namespace Cats
open Polynomial

/-- Pack the first `len` entries in ascending order of degree. -/
noncomputable def pack (len : ℕ) (f : ℕ → Color) : Color[X] :=
  ∑ i ∈ Finset.range len, monomial i (f i)

theorem coeff_pack (len : ℕ) (f : ℕ → Color) (i : ℕ) :
    (pack len f).coeff i = if i < len then f i else 0 := by
  simp [pack, ← C_mul_X_pow_eq_monomial]

theorem degree_pack_lt (len : ℕ) (f : ℕ → Color) :
    (pack len f).degree < len := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_pack, ite_eq_right (not_lt.mpr hi)]

/-- The recurrence has order `d = m + 1`. -/
noncomputable def trinomial (m : ℕ) : Color[X] := X ^ (m + 1) + (X ^ m + 1)

private theorem lower_degree (m : ℕ) :
    ((X : Color[X]) ^ m + 1).degree < ↑(m + 1 : ℕ) := by
  apply (degree_add_le _ _).trans_lt
  rw [degree_X_pow, degree_one]
  exact max_lt (by exact_mod_cast Nat.lt_succ_self m) (by exact_mod_cast Nat.zero_lt_succ m)

theorem trinomial_monic (m : ℕ) : (trinomial m).Monic :=
  monic_X_pow_add (lower_degree m)

theorem degree_trinomial (m : ℕ) : (trinomial m).degree = ↑(m + 1 : ℕ) := by
  unfold trinomial
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact lower_degree m

/-- Apply a polynomial in the forward shift to a sequence at index `j`. -/
noncomputable def act (a : ℕ → Color) (j : ℕ) (p : Color[X]) : Color :=
  p.sum fun i c ↦ c * a (i + j)

private theorem act_add (a : ℕ → Color) (j : ℕ) (p q : Color[X]) :
    act a j (p + q) = act a j p + act a j q :=
  sum_add_index p q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul ..)

private theorem act_monomial (a : ℕ → Color) (j i : ℕ) (c : Color) :
    act a j (monomial i c) = c * a (i + j) :=
  sum_monomial_index c _ (zero_mul _)

variable {m : ℕ} {a : ℕ → Color}

theorem act_trinomial_mul (ha : ∀ t, a (t + (m + 1)) = -(a (t + m) + a t))
    (j : ℕ) (q : Color[X]) : act a j (trinomial m * q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, act_add, hp, hq, zero_add]
  | monomial i c =>
    simp only [trinomial, add_mul, one_mul, X_pow_mul_monomial, act_add, act_monomial]
    rw [Nat.add_right_comm i (m + 1) j, Nat.add_right_comm i m j, ha,
      ← mul_add, ← mul_add, neg_add_cancel, mul_zero]

/-- Coefficients of `X^N mod P` recover any term from a window of length `d`. -/
theorem jump (ha : ∀ t, a (t + (m + 1)) = -(a (t + m) + a t)) (N j : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (X ^ N %ₘ trinomial m).coeff i * a (i + j)) =
      a (N + j) := by
  let r := X ^ N %ₘ trinomial m
  have hr : r.degree < ↑(m + 1 : ℕ) := by
    rw [← degree_trinomial]
    exact degree_modByMonic_lt _ (trinomial_monic m)
  have hs : r.support ⊆ Finset.range (m + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact_mod_cast (le_degree_of_mem_supp i hi).trans_lt hr
  calc
    _ = act a j r := (sum_eq_of_subset (fun i c ↦ c * a (i + j)) (fun _ ↦ zero_mul _) hs).symm
    _ = act a j (X ^ N) := by
      have h := congrArg (act a j) (modByMonic_add_div (X ^ N) (trinomial m))
      rw [act_add, act_trinomial_mul ha, add_zero] at h
      exact h
    _ = a (N + j) := by rw [X_pow_eq_monomial, act_monomial, one_mul]

end Cats
