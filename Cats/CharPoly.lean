module

public import Cats.Model
public import Cats.PolyRing
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option linter.style.header false

/-!
# Cassini's Identity, Exact Characteristic Polynomial, and Lucas Formula

This file formalizes the complete mathematical theory behind `solution-cassini.cpp` and closes
the two results that `docs/article.md` only checked empirically:

1. **Fibonacci polynomials & Cassini's identity**:
   * `fibPoly`: `F_0 = 0`, `F_1 = 1`, `F_{k+2} = -X * (F_{k+1} + F_k)`.
   * `qMatrix_pow`: `Q^k = !![F_{k+1}, -X * F_k; F_k, -X * F_{k-1}]` for `Q = !![-X, -X; 1, 0]`.
   * `cassini_identity`: `F_{k+1} * F_{k-1} - F_k^2 = -X^{k-1}` for all `k ≥ 1`.
   * `fibPoly_coeff` & `fibPoly_eq_sum_binomial`: explicit binomial expansion of `F_k`.
   * `binomMod3_eq`: correctness of the base-3 digit loop via Lucas's theorem mod 3.

2. **Exact characteristic polynomial (for all `n ≥ 3`)**:
   * `cassiniPoly n := (-1)^{n-1} * (F_n + 2 * F_{n-1} + X^{n-2} + 1)`.
   * `stepMatrix_charpoly`: `(stepMatrix hn).charpoly = X * cassiniPoly n` for **every** `n ≥ 3`.
   * `cassiniPoly_annihilates_step`: Cayley–Hamilton gives `cassiniPoly n (M) * M = 0`, so
     `cassiniPoly n` annihilates every post-first-step state `step v`.
   * `aeval_tInv_cassiniPoly`: `Polynomial.aeval (tInv d) (cassiniPoly (d + 1)) = 0` in
     `PolyRing d` for **every** `d ≥ 2`.
-/

@[expose] public section

namespace Cats

open Polynomial Matrix Finset

/-! ### Fibonacci polynomials, Q-matrix, and Cassini's identity -/

/-- Fibonacci-type polynomials `F_k(λ)` over `ZMod 3`:
`F_0 = 0`, `F_1 = 1`, `F_{k+2} = -λ * (F_{k+1} + F_k)`. -/
noncomputable def fibPoly : ℕ → Polynomial (ZMod 3)
  | 0 => 0
  | 1 => 1
  | k + 2 => -X * (fibPoly (k + 1) + fibPoly k)

@[simp] lemma fibPoly_zero : fibPoly 0 = 0 := rfl
@[simp] lemma fibPoly_one : fibPoly 1 = 1 := rfl
lemma fibPoly_two : fibPoly 2 = -X := by simp [fibPoly]
lemma fibPoly_add_two (k : ℕ) : fibPoly (k + 2) = -X * (fibPoly (k + 1) + fibPoly k) := rfl

lemma fibPoly_eval_zero {k : ℕ} (hk : 2 ≤ k) : (fibPoly k).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp [fibPoly_add_two]

/-- The `2 × 2` Fibonacci transfer matrix `Q(λ) = !![-λ, -λ; 1, 0]`. -/
noncomputable def qMatrix : Matrix (Fin 2) (Fin 2) (Polynomial (ZMod 3)) :=
  !![-X, -X; 1, 0]

lemma det_qMatrix : qMatrix.det = X := by
  simp [qMatrix, Matrix.det_fin_two]

/-- Powers of the Q-matrix: `Q^k = !![F_{k+1}, -X * F_k; F_k, -X * F_{k-1}]` for `k ≥ 1`. -/
theorem qMatrix_pow {k : ℕ} (hk : 1 ≤ k) :
    qMatrix ^ k = !![fibPoly (k + 1), -X * fibPoly k; fibPoly k, -X * fibPoly (k - 1)] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [qMatrix, fibPoly]
  | succ m ih =>
    rw [pow_succ', ih]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [qMatrix, Matrix.mul_apply, Fin.sum_univ_two, fibPoly_add_two] <;> ring

lemma det_qMatrix_pow (k : ℕ) : (qMatrix ^ k).det = X ^ k := by
  rw [Matrix.det_pow, det_qMatrix]

/-- Cassini's identity for `fibPoly`: `F_{k+1} * F_{k-1} - F_k^2 = -X^{k-1}` for all `k ≥ 1`. -/
theorem cassini_identity {k : ℕ} (hk : 1 ≤ k) :
    fibPoly (k + 1) * fibPoly (k - 1) - fibPoly k ^ 2 = -(X ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp [fibPoly]
  | succ m ih =>
    have h1 : fibPoly (m + 3) = -X * (fibPoly (m + 2) + fibPoly (m + 1)) :=
      fibPoly_add_two (m + 1)
    have h2 : fibPoly (m + 2) = -X * (fibPoly (m + 1) + fibPoly m) :=
      fibPoly_add_two m
    calc
      fibPoly (m + 3) * fibPoly (m + 1) - fibPoly (m + 2) ^ 2
        = (-X * (fibPoly (m + 2) + fibPoly (m + 1))) * fibPoly (m + 1) -
            fibPoly (m + 2) * (-X * (fibPoly (m + 1) + fibPoly m)) := by
          rw [h1, pow_two]
          nth_rw 3 [h2]
      _ = X * (fibPoly (m + 2) * fibPoly m - fibPoly (m + 1) ^ 2) := by ring
      _ = X * -(X ^ m) := by rw [ih]
      _ = -(X ^ (m + 1)) := by ring

/-- Cassini's monic degree-`(n - 1)` polynomial:
`P_n(λ) = (-1)^{n-1} * (F_n(λ) + 2 * F_{n-1}(λ) + λ^{n-2} + 1)`. -/
noncomputable def cassiniPoly (n : ℕ) : Polynomial (ZMod 3) :=
  C ((-1 : ZMod 3) ^ (n - 1)) * (fibPoly n + 2 * fibPoly (n - 1) + X ^ (n - 2) + 1)

/-- Connection to the `2 × 2` circle-closing determinant from `docs/article.md`:
`det(Q^n - X * I) = X^2 * (-1)^{n-1} * P_n(X)`. -/
theorem det_qMatrix_pow_sub_scalar {n : ℕ} (hn : 2 ≤ n) :
    (qMatrix ^ n - Matrix.scalar (Fin 2) X).det =
      X ^ 2 * C ((-1 : ZMod 3) ^ (n - 1)) * cassiniPoly n := by
  rw [qMatrix_pow (by omega)]
  have hdet :
      (!![fibPoly (n + 1), -X * fibPoly n; fibPoly n, -X * fibPoly (n - 1)] -
        Matrix.scalar (Fin 2) X).det =
      X ^ 2 - X * (fibPoly (n + 1) - X * fibPoly (n - 1)) +
        (-X * (fibPoly (n + 1) * fibPoly (n - 1) - fibPoly n ^ 2)) := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    ring
  rw [hdet, cassini_identity (by omega)]
  have hrec : fibPoly (n + 1) = -X * (fibPoly n + fibPoly (n - 1)) := by
    have h := fibPoly_add_two (n - 1)
    have h1 : n - 1 + 2 = n + 1 := by omega
    have h2 : n - 1 + 1 = n := by omega
    rwa [h1, h2] at h
  rw [hrec]
  unfold cassiniPoly
  have hsign : C ((-1 : ZMod 3) ^ (n - 1)) * C ((-1 : ZMod 3) ^ (n - 1)) = 1 := by
    rw [← map_mul, ← mul_pow]
    simp
  have hpow : (X : Polynomial (ZMod 3)) * X ^ (n - 1) = X ^ 2 * X ^ (n - 2) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  calc
    X ^ 2 - X * (-X * (fibPoly n + fibPoly (n - 1)) - X * fibPoly (n - 1)) +
        -X * -(X ^ (n - 1))
      = X ^ 2 * (fibPoly n + 2 * fibPoly (n - 1) + 1) + X * X ^ (n - 1) := by ring
    _ = X ^ 2 * (fibPoly n + 2 * fibPoly (n - 1) + X ^ (n - 2) + 1) := by
        rw [hpow]; ring
    _ = X ^ 2 * (C ((-1 : ZMod 3) ^ (n - 1)) * C ((-1 : ZMod 3) ^ (n - 1))) *
          (fibPoly n + 2 * fibPoly (n - 1) + X ^ (n - 2) + 1) := by
        rw [hsign, mul_one]
    _ = X ^ 2 * C ((-1 : ZMod 3) ^ (n - 1)) *
          (C ((-1 : ZMod 3) ^ (n - 1)) *
            (fibPoly n + 2 * fibPoly (n - 1) + X ^ (n - 2) + 1)) := by ring

/-- The zero eigenvalue is simple: `P_n(0) = (-1)^{n-1} ≠ 0` for all `n ≥ 3`. -/
theorem cassiniPoly_eval_zero {n : ℕ} (hn : 3 ≤ n) :
    (cassiniPoly n).eval 0 = (-1 : ZMod 3) ^ (n - 1) := by
  unfold cassiniPoly
  simp only [eval_mul, eval_C, eval_add, eval_ofNat, eval_pow, eval_X, eval_one,
    fibPoly_eval_zero (show 2 ≤ n by omega), fibPoly_eval_zero (show 2 ≤ n - 1 by omega),
    zero_pow (show n - 2 ≠ 0 by omega)]
  ring

/-! ### Binomial closed form for `fibPoly` and Lucas's theorem mod 3 -/

/-- Exact coefficient formula for `fibPoly (m + 1)`:
`(fibPoly (m + 1)).coeff j = (-1)^j * C(j, m - j)` for `j ≤ m` and `0` for `j > m`. -/
theorem fibPoly_coeff :
    ∀ (m j : ℕ),
      (fibPoly (m + 1)).coeff j =
        if j ≤ m then (-1 : ZMod 3) ^ j * (Nat.choose j (m - j) : ZMod 3) else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j
    match m with
    | 0 =>
      cases j with
      | zero => simp [fibPoly_one]
      | succ j => simp [fibPoly_one, coeff_one]
    | 1 =>
      cases j with
      | zero => simp [fibPoly_two, coeff_X]
      | succ j =>
        cases j with
        | zero => simp [fibPoly_two, coeff_X]
        | succ j => simp [fibPoly_two, coeff_X]
    | m + 2 =>
      rw [fibPoly_add_two (m + 1), neg_mul, coeff_neg]
      cases j with
      | zero =>
        simp [Nat.choose_eq_zero_of_lt (show 0 < m + 2 by omega)]
      | succ j =>
        rw [coeff_X_mul, coeff_add, ih (m + 1) (by omega) j, ih m (by omega) j]
        by_cases hjm : j ≤ m
        · have h1 : j ≤ m + 1 := by omega
          have h2 : j + 1 ≤ m + 2 := by omega
          simp only [h1, hjm, h2, ↓reduceIte]
          have hsub : m + 1 - j = (m - j) + 1 := by omega
          have hsub2 : m + 2 - (j + 1) = (m - j) + 1 := by omega
          rw [hsub, hsub2, Nat.choose_succ_succ j (m - j), Nat.cast_add, pow_succ]
          ring
        · by_cases hjm1 : j = m + 1
          · subst hjm1
            simp only [le_refl, show ¬ m + 1 ≤ m by omega, ↓reduceIte, Nat.sub_self,
              Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
            rw [pow_succ]
            ring
          · simp only [show ¬ j ≤ m + 1 by omega, hjm, show ¬ j + 1 ≤ m + 2 by omega,
              ↓reduceIte, add_zero, neg_zero]

/-- Binomial sum formula for `fibPoly k` (`k ≥ 1`). -/
theorem fibPoly_eq_sum_binomial {k : ℕ} (hk : 1 ≤ k) :
    fibPoly k =
      ∑ j ∈ range k, C ((-1 : ZMod 3) ^ j * (Nat.choose j (k - 1 - j) : ZMod 3)) * X ^ j := by
  ext j
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range k) j]
  simp only [Finset.mem_range]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [fibPoly_coeff m j]
  simp only [Nat.add_sub_cancel]
  by_cases h : j ≤ m
  · simp [h, show j < m + 1 by omega]
  · simp [h, show ¬ j < m + 1 by omega]

lemma fibPoly_coeff_top (k : ℕ) : (fibPoly (k + 1)).coeff k = (-1 : ZMod 3) ^ k := by
  rw [fibPoly_coeff]
  simp

lemma fibPoly_coeff_of_gt {k j : ℕ} (h : k < j) : (fibPoly (k + 1)).coeff j = 0 := by
  rw [fibPoly_coeff]
  simp [show ¬ j ≤ k by omega]

lemma cassiniPoly_coeff_top {d : ℕ} (hd : 2 ≤ d) :
    (cassiniPoly (d + 1)).coeff d = 1 := by
  unfold cassiniPoly
  simp only [Nat.add_sub_cancel, coeff_C_mul, coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_one]
  rw [fibPoly_coeff_top d]
  have h1 : (fibPoly d).coeff d = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    exact fibPoly_coeff_of_gt (by omega)
  have h2 : d ≠ d + 1 - 2 := by omega
  have h3 : d ≠ 0 := by omega
  simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero]
  rw [← mul_pow]
  simp

/-- Base-3 digit algorithm for `C(n, k) mod 3` (matching `binom_mod3` in `solution-cassini.cpp`). -/
def binomMod3 (n k : ℕ) : ZMod 3 :=
  if n = 0 ∧ k = 0 then 1
  else
    let ni := n % 3
    let ki := k % 3
    if ki > ni then 0
    else
      let factor : ZMod 3 := if ni = 2 ∧ ki = 1 then 2 else 1
      factor * binomMod3 (n / 3) (k / 3)
termination_by n + k
decreasing_by
  have : n / 3 ≤ n := Nat.div_le_self n 3
  have : k / 3 ≤ k := Nat.div_le_self k 3
  by_cases hn0 : n = 0
  · have hk0 : 0 < k := by omega
    have := Nat.div_lt_self hk0 (by decide : 1 < 3)
    omega
  · have := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide : 1 < 3)
    omega

/-- Correctness of `binomMod3` via Lucas's theorem modulo 3. -/
theorem binomMod3_eq (n k : ℕ) : binomMod3 n k = (Nat.choose n k : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction hsum : n + k using Nat.strong_induction_on generalizing n k with
  | ind s ih =>
    rw [binomMod3]
    by_cases h0 : n = 0 ∧ k = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · simp only [h0, ↓reduceIte]
      have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := n) (k := k)
      have hzmod : (Nat.choose n k : ZMod 3) =
          (Nat.choose (n % 3) (k % 3) : ZMod 3) * (Nat.choose (n / 3) (k / 3) : ZMod 3) := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
        exact hlucas
      rw [hzmod]
      have hn3 : n % 3 < 3 := Nat.mod_lt n (by decide)
      have hk3 : k % 3 < 3 := Nat.mod_lt k (by decide)
      by_cases hgt : k % 3 > n % 3
      · simp only [hgt, ↓reduceIte]
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
      · simp only [hgt, ↓reduceIte]
        have hlt : n / 3 + k / 3 < s := by
          have : n / 3 ≤ n := Nat.div_le_self n 3
          have : k / 3 ≤ k := Nat.div_le_self k 3
          by_cases hn0 : n = 0
          · have hk0 : 0 < k := by omega
            have := Nat.div_lt_self hk0 (by decide : 1 < 3)
            omega
          · have := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide : 1 < 3)
            omega
        rw [ih (n / 3 + k / 3) hlt (n / 3) (k / 3) rfl]
        congr 1
        interval_cases hni : n % 3 <;> interval_cases hki : k % 3 <;>
          first | omega | decide

/-! ### Matrix of `mulLeft t` in `PolyRing d` and the determinant `det(X • T - I) = P_{d+1}(X)` -/

/-- Matrix `T` of multiplication by `t = -z - z^2` in the power basis `1, z, …, z^{d-1}`
of `PolyRing d` (for `d ≥ 3`). -/
def tMatrix (d : ℕ) : Matrix (Fin d) (Fin d) (ZMod 3) :=
  fun i j =>
    if j.val + 2 < d then
      (if i.val = j.val + 1 then (-1 : ZMod 3) else 0) +
      (if i.val = j.val + 2 then (-1 : ZMod 3) else 0)
    else if j.val = d - 2 then
      (if i.val = 0 then (1 : ZMod 3) else 0) +
      (if i.val = 1 then (1 : ZMod 3) else 0) +
      (if i.val = d - 1 then (-1 : ZMod 3) else 0)
    else
      (if i.val = 0 then (1 : ZMod 3) else 0) +
      (if i.val = 1 then (2 : ZMod 3) else 0) +
      (if i.val = 2 then (1 : ZMod 3) else 0)

/-- Unit lower-triangular Toeplitz matrix `L_{i, r} = F_{i - r + 1}` (for `r ≤ i`). -/
noncomputable def fibLower (d : ℕ) : Matrix (Fin d) (Fin d) (Polynomial (ZMod 3)) :=
  fun i r => if r.val ≤ i.val then fibPoly (i.val - r.val + 1) else 0

lemma fibLower_isLowerTriangular (d : ℕ) : (fibLower d).IsLowerTriangular := by
  intro i j hij
  unfold fibLower
  have hlt : i.val < j.val := hij
  simp [show ¬ j.val ≤ i.val by omega]

lemma det_fibLower (d : ℕ) : (fibLower d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (fibLower d) (fibLower_isLowerTriangular d)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [fibLower]

/-- The pencil matrix `A = X • T - I` over `(ZMod 3)[X]`. -/
noncomputable def tPencil (d : ℕ) : Matrix (Fin d) (Fin d) (Polynomial (ZMod 3)) :=
  Matrix.scalar (Fin d) (X : Polynomial (ZMod 3)) * (tMatrix d).map C - 1

private lemma fibLower_mul_tPencil_apply (d : ℕ) (i j : Fin d) :
    (fibLower d * tPencil d) i j =
      X * (∑ r : Fin d, fibLower d i r * C (tMatrix d r j)) - fibLower d i j := by
  unfold tPencil
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  have hscalar : ∀ r : Fin d,
      (fibLower d * Matrix.scalar (Fin d) (X : Polynomial (ZMod 3))) i r =
        X * fibLower d i r := by
    intro r
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp [Matrix.scalar_apply, mul_comm]
    · intro k _ hne
      simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne]
    · intro hnot
      exact absurd (Finset.mem_univ r) hnot
  simp_rw [hscalar, Matrix.map_apply, mul_assoc, ← Finset.mul_sum]

private lemma sum_fin_ite_val {d : ℕ} (f : Fin d → Polynomial (ZMod 3)) (a : ℕ) (ha : a < d) :
    (∑ r : Fin d, f r * (if r.val = a then (1 : Polynomial (ZMod 3)) else 0)) = f ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro r _ hne
    have hval : r.val ≠ a := fun h => hne (Fin.ext h)
    simp [hval]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Left block of `fibLower d * tPencil d`: columns `j < d - 2` equal `-e_j`. -/
private lemma fibLower_mul_tPencil_left {d : ℕ} (i j : Fin d) (hj : j.val + 2 < d) :
    (fibLower d * tPencil d) i j = if i = j then -1 else 0 := by
  rw [fibLower_mul_tPencil_apply]
  have hsum :
      (∑ r : Fin d, fibLower d i r * C (tMatrix d r j)) =
        -fibLower d i ⟨j.val + 1, by omega⟩ - fibLower d i ⟨j.val + 2, hj⟩ := by
    have hterm : ∀ r : Fin d,
        fibLower d i r * C (tMatrix d r j) =
          -(fibLower d i r * (if r.val = j.val + 1 then (1 : Polynomial (ZMod 3)) else 0)) -
          (fibLower d i r * (if r.val = j.val + 2 then (1 : Polynomial (ZMod 3)) else 0)) := by
      intro r
      simp only [tMatrix, hj, ↓reduceIte, map_add]
      split_ifs <;> first | omega | simp
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [sum_fin_ite_val _ (j.val + 1) (by omega), sum_fin_ite_val _ (j.val + 2) hj]
  rw [hsum]
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun h => by omega
    simp only [hne, ↓reduceIte, fibLower,
      show ¬ j.val + 1 ≤ i.val by omega,
      show ¬ j.val + 2 ≤ i.val by omega,
      show ¬ j.val ≤ i.val by omega]
    ring
  · by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      subst hij
      simp only [↓reduceIte, fibLower, le_refl, Nat.sub_self, Nat.zero_add, fibPoly_one,
        show ¬ i.val + 1 ≤ i.val by omega,
        show ¬ i.val + 2 ≤ i.val by omega]
      ring
    · by_cases h1 : i.val = j.val + 1
      · have hne : i ≠ j := fun h => by omega
        simp only [hne, ↓reduceIte, fibLower,
          show j.val + 1 ≤ i.val by omega,
          show ¬ j.val + 2 ≤ i.val by omega,
          show j.val ≤ i.val by omega]
        have hs1 : i.val - (j.val + 1) + 1 = 1 := by omega
        have hs0 : i.val - j.val + 1 = 2 := by omega
        rw [hs1, hs0, fibPoly_one, fibPoly_two]
        ring
      · have hne : i ≠ j := fun h => by omega
        simp only [hne, ↓reduceIte, fibLower,
          show j.val + 1 ≤ i.val by omega,
          show j.val + 2 ≤ i.val by omega,
          show j.val ≤ i.val by omega]
        set m := i.val - (j.val + 2)
        have hs0 : i.val - j.val + 1 = m + 3 := by omega
        have hs1 : i.val - (j.val + 1) + 1 = m + 2 := by omega
        have hs2 : i.val - (j.val + 2) + 1 = m + 1 := by omega
        rw [hs0, hs1, hs2, fibPoly_add_two (m + 1)]
        ring

/-- Bottom-right `2 × 2` block `K` of `fibLower d * tPencil d` (for `d ≥ 3`). -/
noncomputable def cassiniBlock (d : ℕ) : Matrix (Fin 2) (Fin 2) (Polynomial (ZMod 3)) :=
  !![-fibPoly d - 1, -fibPoly d - fibPoly (d - 1);
     -fibPoly (d + 1), -fibPoly (d + 1) - fibPoly d - 1]

private lemma fibLower_mul_tPencil_col_sub_two {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (fibLower d * tPencil d) i ⟨d - 2, by omega⟩ =
      X * (fibLower d i ⟨0, by omega⟩ + fibLower d i ⟨1, by omega⟩ -
        fibLower d i ⟨d - 1, by omega⟩) - fibLower d i ⟨d - 2, by omega⟩ := by
  rw [fibLower_mul_tPencil_apply]
  congr 2
  have hterm : ∀ r : Fin d,
      fibLower d i r * C (tMatrix d r ⟨d - 2, by omega⟩) =
        fibLower d i r * (if r.val = 0 then (1 : Polynomial (ZMod 3)) else 0) +
        fibLower d i r * (if r.val = 1 then (1 : Polynomial (ZMod 3)) else 0) -
        fibLower d i r * (if r.val = d - 1 then (1 : Polynomial (ZMod 3)) else 0) := by
    intro r
    simp only [tMatrix, show ¬ d - 2 + 2 < d by omega, ↓reduceIte, map_add]
    split_ifs <;> first | omega | simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_fin_ite_val _ 0 (by omega), sum_fin_ite_val _ 1 (by omega),
    sum_fin_ite_val _ (d - 1) (by omega)]

private lemma fibLower_mul_tPencil_col_sub_one {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (fibLower d * tPencil d) i ⟨d - 1, by omega⟩ =
      X * (fibLower d i ⟨0, by omega⟩ + 2 * fibLower d i ⟨1, by omega⟩ +
        fibLower d i ⟨2, by omega⟩) - fibLower d i ⟨d - 1, by omega⟩ := by
  rw [fibLower_mul_tPencil_apply]
  congr 2
  have hC2 : C (2 : ZMod 3) = (2 : Polynomial (ZMod 3)) := map_ofNat C 2
  have hterm : ∀ r : Fin d,
      fibLower d i r * C (tMatrix d r ⟨d - 1, by omega⟩) =
        fibLower d i r * (if r.val = 0 then (1 : Polynomial (ZMod 3)) else 0) +
        2 * (fibLower d i r * (if r.val = 1 then (1 : Polynomial (ZMod 3)) else 0)) +
        fibLower d i r * (if r.val = 2 then (1 : Polynomial (ZMod 3)) else 0) := by
    intro r
    simp only [tMatrix, show ¬ d - 1 + 2 < d by omega, show d - 1 ≠ d - 2 by omega,
      ↓reduceIte, map_add]
    split_ifs <;> first | omega | simp [hC2, mul_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_fin_ite_val _ 0 (by omega), sum_fin_ite_val _ 1 (by omega),
    sum_fin_ite_val _ 2 (by omega)]

private lemma fibLower_mul_tPencil_block {d : ℕ} (hd : 3 ≤ d) (a b : Fin 2) :
    (fibLower d * tPencil d) ⟨d - 2 + a.val, by omega⟩ ⟨d - 2 + b.val, by omega⟩ =
      cassiniBlock d a b := by
  have hrec_d : fibPoly d = -X * (fibPoly (d - 1) + fibPoly (d - 2)) := by
    have h := fibPoly_add_two (d - 2)
    have h1 : d - 2 + 2 = d := by omega
    have h2 : d - 2 + 1 = d - 1 := by omega
    rwa [h1, h2] at h
  have hrec_d1 : fibPoly (d + 1) = -X * (fibPoly d + fibPoly (d - 1)) := by
    have h := fibPoly_add_two (d - 1)
    have h1 : d - 1 + 2 = d + 1 := by omega
    have h2 : d - 1 + 1 = d := by omega
    rwa [h1, h2] at h
  have hrec_dm1 : fibPoly (d - 1) = -X * (fibPoly (d - 2) + fibPoly (d - 3)) := by
    have h := fibPoly_add_two (d - 3)
    have h1 : d - 3 + 2 = d - 1 := by omega
    have h2 : d - 3 + 1 = d - 2 := by omega
    rwa [h1, h2] at h
  have hidx : (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  fin_cases a <;> fin_cases b
  · -- (0, 0): row d - 2, col d - 2
    change (fibLower d * tPencil d) ⟨d - 2, by omega⟩ ⟨d - 2, by omega⟩ = -fibPoly d - 1
    rw [fibLower_mul_tPencil_col_sub_two hd ⟨d - 2, by omega⟩]
    simp only [fibLower, Nat.zero_le, show 1 ≤ d - 2 by omega,
      show ¬ d - 1 ≤ d - 2 by omega, le_refl, ↓reduceIte, Nat.sub_zero, Nat.sub_self, Nat.zero_add]
    have h1 : d - 2 + 1 = d - 1 := by omega
    have h2 : d - 2 - 1 + 1 = d - 2 := by omega
    rw [h1, h2, fibPoly_one]
    linear_combination hrec_d
  · -- (0, 1): row d - 2, col d - 1
    change (fibLower d * tPencil d) ⟨d - 2, by omega⟩ ⟨d - 2 + 1, by omega⟩ =
      -fibPoly d - fibPoly (d - 1)
    rw [hidx, fibLower_mul_tPencil_col_sub_one hd ⟨d - 2, by omega⟩]
    have hL2 : fibLower d ⟨d - 2, by omega⟩ ⟨2, by omega⟩ = fibPoly (d - 3) := by
      unfold fibLower
      by_cases hd3 : d = 3
      · subst hd3; simp
      · simp only [show 2 ≤ d - 2 by omega, ↓reduceIte]
        congr 1; omega
    rw [hL2]
    simp only [fibLower, Nat.zero_le, show 1 ≤ d - 2 by omega,
      show ¬ d - 1 ≤ d - 2 by omega, ↓reduceIte, Nat.sub_zero]
    have h1 : d - 2 + 1 = d - 1 := by omega
    have h2 : d - 2 - 1 + 1 = d - 2 := by omega
    rw [h1, h2]
    linear_combination hrec_d + hrec_dm1
  · -- (1, 0): row d - 1, col d - 2
    change (fibLower d * tPencil d) ⟨d - 2 + 1, by omega⟩ ⟨d - 2, by omega⟩ = -fibPoly (d + 1)
    rw [hidx, fibLower_mul_tPencil_col_sub_two hd ⟨d - 1, by omega⟩]
    simp only [fibLower, Nat.zero_le, show 1 ≤ d - 1 by omega, le_refl,
      show d - 2 ≤ d - 1 by omega, ↓reduceIte, Nat.sub_zero, Nat.sub_self, Nat.zero_add]
    have h1 : d - 1 + 1 = d := by omega
    have h2 : d - 1 - 1 + 1 = d - 1 := by omega
    have h3 : d - 1 - (d - 2) + 1 = 2 := by omega
    rw [h1, h2, h3, fibPoly_one, fibPoly_two]
    linear_combination hrec_d1
  · -- (1, 1): row d - 1, col d - 1
    change (fibLower d * tPencil d) ⟨d - 2 + 1, by omega⟩ ⟨d - 2 + 1, by omega⟩ =
      -fibPoly (d + 1) - fibPoly d - 1
    rw [hidx, fibLower_mul_tPencil_col_sub_one hd ⟨d - 1, by omega⟩]
    simp only [fibLower, Nat.zero_le, show 1 ≤ d - 1 by omega,
      show 2 ≤ d - 1 by omega, le_refl, ↓reduceIte, Nat.sub_zero, Nat.sub_self, Nat.zero_add]
    have h1 : d - 1 + 1 = d := by omega
    have h2 : d - 1 - 1 + 1 = d - 1 := by omega
    have h3 : d - 1 - 2 + 1 = d - 2 := by omega
    rw [h1, h2, h3, fibPoly_one]
    linear_combination hrec_d1 + hrec_d

/-- Determinant of the `2 × 2` block `K`, evaluated via Cassini's identity. -/
theorem det_cassiniBlock {d : ℕ} (hd : 2 ≤ d) :
    (cassiniBlock d).det = fibPoly (d + 1) + 2 * fibPoly d + X ^ (d - 1) + 1 := by
  simp only [cassiniBlock, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hcas := cassini_identity (show 1 ≤ d by omega)
  linear_combination -hcas

/-- Key determinant theorem: `det(X • T - I) = P_{d + 1}(X)` for every `d ≥ 3`. -/
theorem det_tPencil {d : ℕ} (hd : 3 ≤ d) :
    (tPencil d).det = cassiniPoly (d + 1) := by
  have hdetL : (fibLower d * tPencil d).det = (tPencil d).det := by
    rw [Matrix.det_mul, det_fibLower, one_mul]
  rw [← hdetL]
  let e : Fin (d - 2) ⊕ Fin 2 ≃ Fin d :=
    { toFun := fun x =>
        match x with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr j => ⟨d - 2 + j.val, by omega⟩
      invFun := fun k =>
        if hk : k.val < d - 2 then Sum.inl ⟨k.val, hk⟩
        else Sum.inr ⟨k.val - (d - 2), by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.isLt]
        | inr j =>
          have hnot : ¬ d - 2 + j.val < d - 2 := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun k => by
        by_cases hk : k.val < d - 2
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          apply Fin.ext; dsimp; omega }
  have hreidx : (fibLower d * tPencil d).det =
      (Matrix.reindex e.symm e.symm (fibLower d * tPencil d)).det :=
    (Matrix.det_reindex_self e.symm (fibLower d * tPencil d)).symm
  rw [hreidx]
  set B : Matrix (Fin (d - 2)) (Fin 2) (Polynomial (ZMod 3)) :=
    fun i j => (fibLower d * tPencil d) ⟨i.val, by omega⟩ ⟨d - 2 + j.val, by omega⟩
  have hblocks :
      Matrix.reindex e.symm e.symm (fibLower d * tPencil d) =
        Matrix.fromBlocks (-1) B 0 (cassiniBlock d) := by
    ext x y : 1
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, Matrix.one_apply]
        change (fibLower d * tPencil d) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = _
        rw [fibLower_mul_tPencil_left _ _ (by dsimp; omega)]
        by_cases h : i = j
        · subst h; simp
        · have h' : (⟨i.val, by omega⟩ : Fin d) ≠ ⟨j.val, by omega⟩ := fun he =>
            h (Fin.ext (congrArg (Fin.val : Fin d → ℕ) he))
          simp [h, h']
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂]
        rfl
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        change (fibLower d * tPencil d) ⟨d - 2 + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0
        rw [fibLower_mul_tPencil_left _ _ (by dsimp; omega)]
        have hne : (⟨d - 2 + i.val, by omega⟩ : Fin d) ≠ ⟨j.val, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          dsimp at this; omega
        simp [hne]
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂]
        exact fibLower_mul_tPencil_block hd i j
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Matrix.det_one, mul_one,
    Fintype.card_fin, det_cassiniBlock (by omega)]
  unfold cassiniPoly
  have hsign : (-1 : Polynomial (ZMod 3)) ^ (d - 2) = C ((-1 : ZMod 3) ^ d) := by
    have hpow : (-1 : Polynomial (ZMod 3)) ^ d = (-1 : Polynomial (ZMod 3)) ^ (d - 2) := by
      have hd2 : d = (d - 2) + 2 := by omega
      conv_lhs => rw [hd2]
      rw [pow_add]
      ring
    rw [← hpow, map_pow, map_neg, map_one]
  simp only [Nat.add_sub_cancel, show d + 1 - 2 = d - 1 by omega]
  rw [hsign]

/-! ### Reading off `det(T) = 1` from the degree-`d` coefficient of `det(X • T - I)` -/

private lemma coeff_prod_X_mul_C_sub {ι : Type*} (s : Finset ι)
    (a b : ι → ZMod 3) :
    (∏ i ∈ s, (X * C (a i) - C (b i))).coeff s.card = (∏ i ∈ s, a i) ∧
    ∀ k : ℕ, s.card < k → (∏ i ∈ s, (X * C (a i) - C (b i))).coeff k = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro k hk
    simp [coeff_one, show k ≠ 0 by omega]
  | @insert x s hx ih =>
    obtain ⟨htop, hhi⟩ := ih
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    set p := ∏ i ∈ s, (X * C (a i) - C (b i))
    have hcoeff : ∀ k : ℕ,
        ((X * C (a x) - C (b x)) * p).coeff k =
          (if 1 ≤ k then a x * p.coeff (k - 1) else 0) - b x * p.coeff k := by
      intro k
      rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul]
      have hX : (X * (C (a x) * p)).coeff k =
          if 1 ≤ k then (C (a x) * p).coeff (k - 1) else 0 := by
        simpa [pow_one] using coeff_X_pow_mul' (C (a x) * p) 1 k
      rw [hX]
      by_cases hk : 1 ≤ k <;> simp [hk, coeff_C_mul]
    refine ⟨?_, ?_⟩
    · rw [hcoeff (s.card + 1)]
      simp only [show 1 ≤ s.card + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        htop, hhi (s.card + 1) (by omega), mul_zero, sub_zero]
    · intro k hk
      rw [hcoeff k]
      simp only [show 1 ≤ k by omega, ↓reduceIte,
        hhi (k - 1) (by omega), hhi k (by omega), mul_zero, sub_zero]

private lemma coeff_det_tPencil (d : ℕ) :
    (tPencil d).det.coeff d = (tMatrix d).det := by
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, coeff_intCast_mul]
  congr 1
  have hprod :
      (∏ i : Fin d, tPencil d (σ i) i) =
        ∏ i ∈ (Finset.univ : Finset (Fin d)),
          (X * C (tMatrix d (σ i) i) - C (if σ i = i then (1 : ZMod 3) else 0)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold tPencil
    rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.map_apply,
        Matrix.one_apply]
      split_ifs <;> simp
    · intro k _ hne
      simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne.symm]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hprod]
  have hcard : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
  have hres := (coeff_prod_X_mul_C_sub (Finset.univ : Finset (Fin d))
    (fun i => tMatrix d (σ i) i) (fun i => if σ i = i then 1 else 0)).1
  rwa [hcard] at hres

/-- The backward-step matrix `T` is unimodular: `det(T) = 1` for every `d ≥ 3`. -/
theorem det_tMatrix {d : ℕ} (hd : 3 ≤ d) : (tMatrix d).det = 1 := by
  rw [← coeff_det_tPencil, det_tPencil hd, cassiniPoly_coeff_top (by omega)]

/-! ### Exact characteristic polynomial of `stepMatrix` for all `n ≥ 3` -/

/-- Interpret a coordinate vector `g : Fin d → ZMod 3` as a degree `< d` polynomial. -/
noncomputable def vecToPoly {d : ℕ} (g : Fin d → ZMod 3) : Polynomial (ZMod 3) :=
  ∑ i : Fin d, C (g i) * X ^ i.val

lemma coeff_vecToPoly {d : ℕ} (g : Fin d → ZMod 3) (k : ℕ) :
    (vecToPoly g).coeff k = if hk : k < d then g ⟨k, hk⟩ else 0 := by
  unfold vecToPoly
  rw [finsetSum_coeff]
  by_cases hk : k < d
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [coeff_X_pow]
    · intro i _ hne
      have hval : k ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [coeff_X_pow, hval]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hval : k ≠ i.val := by omega
    simp [coeff_X_pow, hval]

lemma natDegree_vecToPoly_lt {d : ℕ} (hd : 1 ≤ d) (g : Fin d → ZMod 3) :
    (vecToPoly g).natDegree < d := by
  by_cases h0 : vecToPoly g = 0
  · simp [h0]; omega
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_vecToPoly]
    simp [show ¬ k < d by omega]

/-- `tMatrix d` represents left multiplication by `tElem d` in `PolyRing d`. -/
lemma mkQ_vecToPoly_tMatrix_mulVec {d : ℕ} (hd : 3 ≤ d) (g : Fin d → ZMod 3) :
    mkQ d (vecToPoly (tMatrix d *ᵥ g)) = tElem d * mkQ d (vecToPoly g) := by
  have hQ2 : mkQ d (C (2 : ZMod 3)) = (2 : PolyRing d) := by
    rw [map_ofNat, map_ofNat]
  have hcol : ∀ j : Fin d,
      mkQ d (∑ i : Fin d, C (tMatrix d i j) * X ^ i.val) = tElem d * zVar d ^ j.val := by
    intro j
    have hpow_z : ∀ k : ℕ, mkQ d (X ^ k) = zVar d ^ k := fun k => by rw [map_pow]; rfl
    simp only [map_sum, map_mul, hpow_z]
    by_cases hj : j.val + 2 < d
    · have hterm : ∀ i : Fin d,
          mkQ d (C (tMatrix d i j)) * zVar d ^ i.val =
            -(if i.val = j.val + 1 then zVar d ^ i.val else 0) -
            (if i.val = j.val + 2 then zVar d ^ i.val else 0) := by
        intro i
        simp only [tMatrix, hj, ↓reduceIte, map_add]
        split_ifs <;> first | omega | simp
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hs1 : (∑ i : Fin d, if i.val = j.val + 1 then zVar d ^ i.val else 0) =
          zVar d ^ (j.val + 1) := by
        rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · simp
        · intro i _ hne; simp [show i.val ≠ j.val + 1 from fun h => hne (Fin.ext h)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hs2 : (∑ i : Fin d, if i.val = j.val + 2 then zVar d ^ i.val else 0) =
          zVar d ^ (j.val + 2) := by
        rw [Finset.sum_eq_single ⟨j.val + 2, hj⟩]
        · simp
        · intro i _ hne; simp [show i.val ≠ j.val + 2 from fun h => hne (Fin.ext h)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hs1, hs2]
      unfold tElem; ring
    · by_cases hj2 : j.val = d - 2
      · have hterm : ∀ i : Fin d,
            mkQ d (C (tMatrix d i j)) * zVar d ^ i.val =
              (if i.val = 0 then zVar d ^ i.val else 0) +
              (if i.val = 1 then zVar d ^ i.val else 0) -
              (if i.val = d - 1 then zVar d ^ i.val else 0) := by
          intro i
          simp only [tMatrix, hj, ↓reduceIte]
          simp only [hj2, ↓reduceIte, map_add]
          split_ifs <;> first | omega | simp
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hs0 : (∑ i : Fin d, if i.val = 0 then zVar d ^ i.val else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro i _ hne; simp [show i.val ≠ 0 from fun h => hne (Fin.ext h)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hs1 : (∑ i : Fin d, if i.val = 1 then zVar d ^ i.val else 0) = zVar d := by
          rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · simp
          · intro i _ hne; simp [show i.val ≠ 1 from fun h => hne (Fin.ext h)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hsd : (∑ i : Fin d, if i.val = d - 1 then zVar d ^ i.val else 0) =
            zVar d ^ (d - 1) := by
          rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
          · simp
          · intro i _ hne; simp [show i.val ≠ d - 1 from fun h => hne (Fin.ext h)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hs0, hs1, hsd, hj2]
        unfold tElem
        have hp1 : zVar d * zVar d ^ (d - 2) = zVar d ^ (d - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hp2 : zVar d ^ 2 * zVar d ^ (d - 2) = zVar d ^ d := by
          rw [← pow_add]; congr 1; omega
        linear_combination (zVar_pow_add_zVar_add_one d) + hp1 + hp2
      · have hj1 : j.val = d - 1 := by omega
        have hterm : ∀ i : Fin d,
            mkQ d (C (tMatrix d i j)) * zVar d ^ i.val =
              (if i.val = 0 then zVar d ^ i.val else 0) +
              2 * (if i.val = 1 then zVar d ^ i.val else 0) +
              (if i.val = 2 then zVar d ^ i.val else 0) := by
          intro i
          simp only [tMatrix, hj, ↓reduceIte]
          simp only [hj2, ↓reduceIte, map_add]
          split_ifs <;> first | omega | simp [hQ2]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs0 : (∑ i : Fin d, if i.val = 0 then zVar d ^ i.val else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro i _ hne; simp [show i.val ≠ 0 from fun h => hne (Fin.ext h)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hs1 : (∑ i : Fin d, if i.val = 1 then zVar d ^ i.val else 0) = zVar d := by
          rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · simp
          · intro i _ hne; simp [show i.val ≠ 1 from fun h => hne (Fin.ext h)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hs2 : (∑ i : Fin d, if i.val = 2 then zVar d ^ i.val else 0) = zVar d ^ 2 := by
          rw [Finset.sum_eq_single ⟨2, by omega⟩]
          · simp
          · intro i _ hne; simp [show i.val ≠ 2 from fun h => hne (Fin.ext h)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hs0, hs1, hs2, hj1]
        unfold tElem
        have hp1 : zVar d * zVar d ^ (d - 1) = zVar d ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hp2 : zVar d ^ 2 * zVar d ^ (d - 1) = zVar d * zVar d ^ d := by
          rw [pow_two, mul_assoc, hp1]
        linear_combination (1 + zVar d) * (zVar_pow_add_zVar_add_one d) + hp1 + hp2
  unfold vecToPoly
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow]
  change ∑ i : Fin d, (∑ j : Fin d, mkQ d (C (tMatrix d i j)) * mkQ d (C (g j))) * zVar d ^ i.val =
    tElem d * ∑ j : Fin d, mkQ d (C (g j)) * zVar d ^ j.val
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol' : (∑ i : Fin d, mkQ d (C (tMatrix d i j)) * zVar d ^ i.val) =
      tElem d * zVar d ^ j.val := by
    simpa [zVar, map_sum, map_mul, map_pow] using hcol j
  calc
    ∑ i : Fin d, mkQ d (C (tMatrix d i j)) * mkQ d (C (g j)) * zVar d ^ i.val
      = mkQ d (C (g j)) * ∑ i : Fin d, mkQ d (C (tMatrix d i j)) * zVar d ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = mkQ d (C (g j)) * (tElem d * zVar d ^ j.val) := by rw [hcol']
    _ = tElem d * (mkQ d (C (g j)) * zVar d ^ j.val) := by ring

/-- `e₀ - e₁` lies in the kernel of `step` (for every `n ≥ 3`). -/
lemma step_ker_vec {n : ℕ} (hn : 3 ≤ n) :
    step (by omega)
      (fun k : Fin n => if k.val = 0 then (1 : ZMod 3) else if k.val = 1 then -1 else 0) = 0 := by
  set u : Fin n → ZMod 3 :=
    fun k => if k.val = 0 then 1 else if k.val = 1 then -1 else 0
  have hc0 : talkVal (by omega) u 0 = 0 := by
    rw [talkVal_zero (by omega) u]
    simp [u]
  have hcmid : ∀ i : ℕ, i < n - 1 → talkVal (by omega) u i = 0 := by
    intro i hi
    induction i with
    | zero => exact hc0
    | succ i ih =>
      rw [talkVal_first_step (by omega) u (i + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel, ih (by omega), zero_add, u,
        show i + 1 + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 1 by omega, ↓reduceIte, neg_zero]
  have hclast : talkVal (by omega) u (n - 1) = 0 := by
    rw [talkVal_last_first_step (by omega) u, hcmid (n - 2) (by omega), hc0]
    simp
  funext ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [step_zero (by omega) u, hclast]; rfl
  · by_cases hklast : k = n - 1
    · subst hklast
      rw [step_of_pos (by omega) u (n - 1) (by omega) (by omega), hclast]; rfl
    · rw [step_of_pos (by omega) u k (by omega) hk, hcmid k (by omega)]; rfl

/-- Explicit direct-sum change of basis `(Unit ⊕ Fin (n - 1) → ZMod 3) ≃ₗ (Fin n → ZMod 3)`
separating `ker(M)` (`e₀ - e₁`) from the post-first-step subspace `{w | w 0 = w (n - 1)}`
in polynomial-encoding coordinates. -/
def catsEquiv {n : ℕ} (hn : 4 ≤ n) :
    (Unit ⊕ Fin (n - 1) → ZMod 3) ≃ₗ[ZMod 3] (Fin n → ZMod 3) where
  toFun f k :=
    if k.val = 0 then f (Sum.inl ()) - f (Sum.inr ⟨0, by omega⟩)
    else if k.val = 1 then -f (Sum.inl ()) + f (Sum.inr ⟨1, by omega⟩)
    else if hk : k.val < n - 1 then f (Sum.inr ⟨k.val, hk⟩)
    else -f (Sum.inr ⟨0, by omega⟩)
  invFun v x :=
    match x with
    | Sum.inl () => v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩
    | Sum.inr j =>
      if j.val = 0 then -v ⟨n - 1, by omega⟩
      else if j.val = 1 then v ⟨1, by omega⟩ + v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩
      else v ⟨j.val, by omega⟩
  map_add' f g := by
    funext k; dsimp; split_ifs <;> ring
  map_smul' c f := by
    funext k; dsimp; split_ifs <;> ring
  left_inv f := by
    funext x
    cases x with
    | inl u =>
      cases u
      dsimp
      have h1 : (n - 1 : ℕ) ≠ 0 := by omega
      have h2 : (n - 1 : ℕ) ≠ 1 := by omega
      have h3 : ¬ (n - 1 : ℕ) < n - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      ring
    | inr j =>
      dsimp
      have h1 : (n - 1 : ℕ) ≠ 0 := by omega
      have h2 : (n - 1 : ℕ) ≠ 1 := by omega
      have h3 : ¬ (n - 1 : ℕ) < n - 1 := by omega
      by_cases hj0 : j.val = 0
      · have hj : (⟨0, by omega⟩ : Fin (n - 1)) = j := Fin.ext hj0.symm
        simp only [hj0, h1, h2, h3, ↓reduceIte, ↓reduceDIte, hj]
        ring
      · by_cases hj1 : j.val = 1
        · have hj : (⟨1, by omega⟩ : Fin (n - 1)) = j := Fin.ext hj1.symm
          simp only [hj1, one_ne_zero, h1, h2, h3, ↓reduceIte, ↓reduceDIte, hj]
          ring
        · simp only [hj0, hj1, ↓reduceIte, j.isLt]
  right_inv v := by
    funext ⟨k, hk⟩
    dsimp
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [one_ne_zero, ↓reduceIte]
        ring
      · by_cases hkd : k < n - 1
        · simp [hk0, hk1, hkd]
        · have hklast : k = n - 1 := by omega
          subst hklast
          simp only [hk0, hk1, hkd, ↓reduceIte, ↓reduceDIte]
          ring

/-- The `(n - 1) × (n - 1)` matrix of `step` in the polynomial-encoding basis `1, z, …, z^{d-1}`. -/
noncomputable def stepBlockMatrix {n : ℕ} (hn : 4 ≤ n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 3) :=
  fun i j =>
    LinearMap.toMatrix'
      ((catsEquiv hn).symm.toLinearMap.comp ((stepLin (by omega)).comp (catsEquiv hn).toLinearMap))
      (Sum.inr i) (Sum.inr j)

private lemma catsEquiv_conj_eq_fromBlocks {n : ℕ} (hn : 4 ≤ n) :
    LinearMap.toMatrix'
      ((catsEquiv hn).symm.toLinearMap.comp
        ((stepLin (by omega)).comp (catsEquiv hn).toLinearMap)) =
      Matrix.fromBlocks (0 : Matrix Unit Unit (ZMod 3)) 0 0 (stepBlockMatrix hn) := by
  set L := (catsEquiv hn).symm.toLinearMap.comp
    ((stepLin (by omega)).comp (catsEquiv hn).toLinearMap)
  have hcol0 : L (Pi.single (Sum.inl ()) 1) = 0 := by
    have hmap : catsEquiv hn (Pi.single (Sum.inl ()) 1) =
        fun k : Fin n => if k.val = 0 then (1 : ZMod 3) else if k.val = 1 then -1 else 0 := by
      funext ⟨k, hk⟩
      simp only [catsEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : k = 1
        · subst hk1; simp
        · by_cases hkd : k < n - 1
          · simp [hk0, hk1, hkd]
          · simp [hk0, hk1, hkd]
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, stepLin_apply]
    rw [hmap, step_ker_vec (by omega), map_zero]
  have hrow0 : ∀ f, L f (Sum.inl ()) = 0 := by
    intro f
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, stepLin_apply]
    change (step (by omega) (catsEquiv hn f)) ⟨0, by omega⟩ -
      (step (by omega) (catsEquiv hn f)) ⟨n - 1, by omega⟩ = 0
    rw [step_zero_eq_last (by omega), sub_self]
  ext x y
  cases x with
  | inl u =>
    cases u
    cases y with
    | inl v =>
      cases v
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, LinearMap.toMatrix'_apply]
      exact hrow0 _
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearMap.toMatrix'_apply]
      exact hrow0 _
  | inr i =>
    cases y with
    | inl v =>
      cases v
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix'_apply]
      rw [hcol0]; rfl
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂]
      rfl

/-- `stepBlockMatrix` is the inverse of `tMatrix`: `T * S_d = I`. -/
theorem tMatrix_mul_stepBlockMatrix {n : ℕ} (hn : 4 ≤ n) :
    tMatrix (n - 1) * stepBlockMatrix hn = 1 := by
  set d := n - 1
  set Mblk := LinearMap.toMatrix'
    ((catsEquiv hn).symm.toLinearMap.comp ((stepLin (by omega)).comp (catsEquiv hn).toLinearMap))
  have hmulVec : ∀ g : Fin d → ZMod 3, (tMatrix d * stepBlockMatrix hn) *ᵥ g = g := by
    intro g
    set w := catsEquiv hn (Sum.elim 0 g)
    have hw_eq : w ⟨0, by omega⟩ = w ⟨n - 1, by omega⟩ := by
      simp [w, catsEquiv, show (n - 1 : ℕ) ≠ 0 by omega, show (n - 1 : ℕ) ≠ 1 by omega]
    have henc_w : encodePoly (by omega) w = vecToPoly g := by
      ext k
      rw [coeff_vecToPoly]
      by_cases hk0 : k = 0
      · subst hk0
        rw [coeff_encodePoly_zero]
        simp [w, catsEquiv, show 0 < d by omega]
      · by_cases hkd : k < d
        · rw [coeff_encodePoly_mid (by omega) w k (by omega) hkd]
          have hkn : k < n - 1 := hkd
          by_cases hk1 : k = 1
          · subst hk1
            simp [w, catsEquiv, hkd]
          · simp [w, catsEquiv, hk0, hk1, hkd, hkn]
        · rw [coeff_encodePoly_ge (by omega) w k (by omega)]
          simp [hkd]
    have hS_g : stepBlockMatrix hn *ᵥ g =
        fun i => (encodePoly (by omega) (step (by omega) w)).coeff i.val := by
      have hMblk : Mblk =
          Matrix.fromBlocks (0 : Matrix Unit Unit (ZMod 3)) 0 0 (stepBlockMatrix hn) :=
        catsEquiv_conj_eq_fromBlocks hn
      have happ : (Mblk *ᵥ Sum.elim 0 g) = (catsEquiv hn).symm (step (by omega) w) := by
        simp [Mblk, w]
      funext i
      have hi : (Mblk *ᵥ Sum.elim 0 g) (Sum.inr i) = (stepBlockMatrix hn *ᵥ g) i := by
        rw [hMblk]
        simp [Matrix.fromBlocks_mulVec]
      rw [← hi, happ]
      set w' := step (by omega) w
      have hw'eq : w' ⟨0, by omega⟩ = w' ⟨n - 1, by omega⟩ := step_zero_eq_last (by omega) w
      change (catsEquiv hn).symm w' (Sum.inr i) = (encodePoly (by omega) w').coeff i.val
      dsimp [catsEquiv]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, coeff_encodePoly_zero, hw'eq]
      · by_cases hi1 : i.val = 1
        · simp only [hi1, one_ne_zero, ↓reduceIte, hw'eq]
          rw [coeff_encodePoly_mid (by omega) w' 1 (by omega) (by omega)]
          ring
        · simp only [hi0, hi1, ↓reduceIte,
            coeff_encodePoly_mid (by omega) w' i.val (by omega) i.isLt]
    have henc_w' : vecToPoly (stepBlockMatrix hn *ᵥ g) =
        encodePoly (by omega) (step (by omega) w) := by
      ext k
      rw [coeff_vecToPoly]
      by_cases hkd : k < n - 1
      · simp [hkd, hS_g]
      · simp only [hkd, ↓reduceDIte]
        exact (coeff_encodePoly_ge (by omega) (step (by omega) w) k (by omega)).symm
    have hmkQ : mkQ d (vecToPoly ((tMatrix d * stepBlockMatrix hn) *ᵥ g)) =
        mkQ d (vecToPoly g) := by
      rw [← Matrix.mulVec_mulVec, mkQ_vecToPoly_tMatrix_mulVec (by omega), henc_w']
      change tElem d * encode (by omega) (step (by omega) w) = mkQ d (vecToPoly g)
      rw [tElem_mul_encode_step (by omega) w hw_eq]
      unfold encode
      rw [henc_w]
    have hpoly : vecToPoly ((tMatrix d * stepBlockMatrix hn) *ᵥ g) = vecToPoly g :=
      eq_of_mkQ_eq_of_natDegree_lt (by omega)
        (natDegree_vecToPoly_lt (by omega) _) (natDegree_vecToPoly_lt (by omega) _) hmkQ
    funext i
    have hc := congrArg (fun p : Polynomial (ZMod 3) => p.coeff i.val) hpoly
    simpa [coeff_vecToPoly, i.isLt] using hc
  ext i j
  have h := congrFun (hmulVec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-- Characteristic polynomial of `stepBlockMatrix hn`: equals `cassiniPoly n` for all `n ≥ 4`. -/
theorem stepBlockMatrix_charpoly {n : ℕ} (hn : 4 ≤ n) :
    (stepBlockMatrix hn).charpoly = cassiniPoly n := by
  set d := n - 1
  have hTS : tMatrix d * stepBlockMatrix hn = 1 := tMatrix_mul_stepBlockMatrix hn
  have hmul : (tMatrix d).map C * (stepBlockMatrix hn).charmatrix = tPencil d := by
    unfold Matrix.charmatrix tPencil
    rw [Matrix.mul_sub, RingHom.mapMatrix_apply, ← Matrix.map_mul, hTS,
      Matrix.map_one _ (map_zero C) (map_one C)]
    congr 1
    exact (Matrix.scalar_comm (X : Polynomial (ZMod 3))
      (fun r => Commute.all X r) ((tMatrix d).map C)).symm
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul] at hdet
  have hdetT : ((tMatrix d).map C).det = 1 := by
    have h := RingHom.map_det C (tMatrix d)
    rw [RingHom.mapMatrix_apply] at h
    rw [← h, det_tMatrix (by omega), map_one]
  rw [hdetT, one_mul] at hdet
  change (stepBlockMatrix hn).charpoly = (tPencil d).det at hdet
  rw [hdet, det_tPencil (by omega)]
  congr 1
  omega

/-- Exact characteristic polynomial for `n = 3`. -/
theorem stepMatrix_charpoly_three :
    (stepMatrix (n := 3) (by omega)).charpoly = X * cassiniPoly 3 := by
  have hM : stepMatrix (n := 3) (by omega) = !![0, 0, 1; 1, 1, 2; 0, 0, 1] := by
    ext i j
    rw [stepMatrix, LinearMap.toMatrix'_apply, stepLin_apply]
    fin_cases i <;> fin_cases j <;> decide
  rw [hM]
  unfold Matrix.charpoly Matrix.charmatrix cassiniPoly
  have hC2 : C (2 : ZMod 3) = (2 : Polynomial (ZMod 3)) := map_ofNat C 2
  simp [Matrix.det_fin_three, fibPoly, hC2]
  ring

/-- **Main Characteristic Polynomial Theorem**: for every `n ≥ 3`,
`det(λI - M) = λ * P_n(λ)`. -/
theorem stepMatrix_charpoly {n : ℕ} (hn : 3 ≤ n) :
    (stepMatrix (n := n) (by omega)).charpoly = X * cassiniPoly n := by
  by_cases hn3 : n = 3
  · subst hn3; exact stepMatrix_charpoly_three
  · have hn4 : 4 ≤ n := by omega
    set P : Matrix (Fin n) (Unit ⊕ Fin (n - 1)) (ZMod 3) :=
      LinearMap.toMatrix' (catsEquiv hn4).toLinearMap
    set Q : Matrix (Unit ⊕ Fin (n - 1)) (Fin n) (ZMod 3) :=
      LinearMap.toMatrix' (catsEquiv hn4).symm.toLinearMap
    have hPQ : P * Q = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hc : (catsEquiv hn4).toLinearMap.comp (catsEquiv hn4).symm.toLinearMap =
          LinearMap.id :=
        LinearMap.ext fun v => (catsEquiv hn4).apply_symm_apply v
      rw [hc, LinearMap.toMatrix'_id]
    have hMblk : Q * stepMatrix (n := n) (by omega) * P =
        Matrix.fromBlocks (0 : Matrix Unit Unit (ZMod 3)) 0 0 (stepBlockMatrix hn4) := by
      rw [← catsEquiv_conj_eq_fromBlocks hn4]
      simp [P, Q, stepMatrix, LinearMap.toMatrix'_comp, Matrix.mul_assoc]
    have hcomm := Matrix.charpoly_mul_comm' Q (stepMatrix (n := n) (by omega) * P)
    rw [← Matrix.mul_assoc, hMblk, Matrix.mul_assoc, hPQ, Matrix.mul_one] at hcomm
    have hcard : Fintype.card (Unit ⊕ Fin (n - 1)) = Fintype.card (Fin n) := by
      simp; omega
    rw [hcard] at hcomm
    have hchar : (Matrix.fromBlocks (0 : Matrix Unit Unit (ZMod 3)) 0 0
        (stepBlockMatrix hn4)).charpoly = (stepMatrix (n := n) (by omega)).charpoly :=
      (monic_X_pow (Fintype.card (Fin n))).isRegular.left hcomm
    rw [← hchar, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_unit,
      pow_one, stepBlockMatrix_charpoly hn4]

/-! ### Corollaries: Cayley–Hamilton on `Im(M)` and `P_n(t⁻¹) = 0` in `PolyRing d` -/

/-- By Cayley–Hamilton, `P_n(M) * M = 0` for every `n ≥ 3`. -/
theorem aeval_stepMatrix_cassiniPoly_mul {n : ℕ} (hn : 3 ≤ n) :
    Polynomial.aeval (stepMatrix (n := n) (by omega)) (cassiniPoly n) *
      stepMatrix (n := n) (by omega) = 0 := by
  have hch := Matrix.aeval_self_charpoly (stepMatrix (n := n) (by omega))
  rw [stepMatrix_charpoly hn, mul_comm, map_mul, aeval_X] at hch
  exact hch

/-- `cassiniPoly n` annihilates every post-first-step state `step v`. -/
theorem cassiniPoly_annihilates_step {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ZMod 3) :
    Polynomial.aeval (stepMatrix (n := n) (by omega)) (cassiniPoly n) *ᵥ
      step (by omega) v = 0 := by
  rw [← stepMatrix_mulVec, Matrix.mulVec_mulVec, aeval_stepMatrix_cassiniPoly_mul hn,
    Matrix.zero_mulVec]

/-- Cassini's `P_{d+1}` vanishes at `t⁻¹` in `PolyRing d` for **every** `d ≥ 2`
(closing the empirical check in `docs/article.md`, which verified up to `n = 59`). -/
theorem aeval_tInv_cassiniPoly {d : ℕ} (hd : 2 ≤ d) :
    Polynomial.aeval (tInv d) (cassiniPoly (d + 1)) = 0 := by
  by_cases hd2 : d = 2
  · subst hd2
    have ht1 : tInv 2 = 1 := by
      have hte : tElem 2 = 1 := by
        unfold tElem
        linear_combination -(zVar_pow_add_zVar_add_one 2)
      calc
        tInv 2 = 1 * tInv 2 := (one_mul _).symm
        _ = tElem 2 * tInv 2 := by rw [hte]
        _ = 1 := tElem_mul_tInv (by omega)
    rw [ht1]
    unfold cassiniPoly
    simp [fibPoly, map_ofNat]
    ring
  · have hd3 : 3 ≤ d := by omega
    set n := d + 1
    have hn4 : 4 ≤ n := by omega
    set S : Matrix (Fin d) (Fin d) (ZMod 3) := stepBlockMatrix hn4
    have hTS : tMatrix d * S = 1 := tMatrix_mul_stepBlockMatrix hn4
    have hS_step : ∀ g : Fin d → ZMod 3,
        mkQ d (vecToPoly (S *ᵥ g)) = tInv d * mkQ d (vecToPoly g) := by
      intro g
      calc
        mkQ d (vecToPoly (S *ᵥ g))
          = tInv d * (tElem d * mkQ d (vecToPoly (S *ᵥ g))) := by
            rw [← mul_assoc, tInv_mul_tElem (by omega), one_mul]
        _ = tInv d * mkQ d (vecToPoly (tMatrix d *ᵥ (S *ᵥ g))) := by
            rw [mkQ_vecToPoly_tMatrix_mulVec hd3]
        _ = tInv d * mkQ d (vecToPoly g) := by
            rw [Matrix.mulVec_mulVec, hTS, Matrix.one_mulVec]
    have hS_pow : ∀ (m : ℕ) (g : Fin d → ZMod 3),
        mkQ d (vecToPoly ((S ^ m) *ᵥ g)) = tInv d ^ m * mkQ d (vecToPoly g) := by
      intro m
      induction m with
      | zero => intro g; simp
      | succ m ih =>
        intro g
        rw [pow_succ', ← Matrix.mulVec_mulVec, hS_step, ih, pow_succ', mul_assoc]
    have hS_aeval : ∀ (p : Polynomial (ZMod 3)) (g : Fin d → ZMod 3),
        mkQ d (vecToPoly ((Polynomial.aeval S p) *ᵥ g)) =
          Polynomial.aeval (tInv d) p * mkQ d (vecToPoly g) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        intro g
        rw [map_add, map_add, Matrix.add_mulVec, add_mul]
        have hvec_add : vecToPoly (Polynomial.aeval S p *ᵥ g + Polynomial.aeval S q *ᵥ g) =
            vecToPoly (Polynomial.aeval S p *ᵥ g) + vecToPoly (Polynomial.aeval S q *ᵥ g) := by
          unfold vecToPoly
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        rw [hvec_add, map_add, hp, hq]
      | monomial m c =>
        intro g
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X,
          aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, Matrix.smul_mulVec, smul_mul_assoc]
        have hvec_smul : vecToPoly (c • ((S ^ m) *ᵥ g)) = C c * vecToPoly ((S ^ m) *ᵥ g) := by
          unfold vecToPoly
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        rw [hvec_smul, map_mul, hS_pow m g]
        have hCsmul : mkQ d (C c) = c • (1 : PolyRing d) := by
          rw [Algebra.smul_def, mul_one]
          rfl
        rw [hCsmul, smul_mul_assoc, one_mul]
    have hch : Polynomial.aeval S (cassiniPoly n) = 0 := by
      have h := Matrix.aeval_self_charpoly S
      rwa [stepBlockMatrix_charpoly hn4] at h
    set e0 : Fin d → ZMod 3 := Pi.single ⟨0, by omega⟩ 1
    have he0 : mkQ d (vecToPoly e0) = 1 := by
      have hv : vecToPoly e0 = 1 := by
        unfold vecToPoly
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro i _ hne
          simp [e0, Pi.single_eq_of_ne hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hv, map_one]
    have hres := hS_aeval (cassiniPoly n) e0
    rw [hch, Matrix.zero_mulVec, he0, mul_one] at hres
    have hzero : vecToPoly (0 : Fin d → ZMod 3) = 0 := by simp [vecToPoly]
    rw [hzero, map_zero] at hres
    exact hres.symm

end Cats
