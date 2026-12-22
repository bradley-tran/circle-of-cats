module

public import Cats.Model
public import Cats.Talks
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Polynomial-Ring Encoding and Frobenius Base-3 Powering

This file formalizes the mathematics behind `solution-polyring.cpp`:
* Set `d = n - 1` (`n ≥ 3`, so `d ≥ 2`) and consider the quotient ring
  `PolyRing d := (ZMod 3)[X] ⧸ Ideal.span {X^d + X + 1}`.
* Let `z` be the image of `X` and `t = -z - z^2`. Then `t = z^(d + 1)` is a unit in `PolyRing d`,
  with an explicit closed-form inverse `invTPoly d` depending on the parity of `d`.
* Any post-first-step state `w` (satisfying `w 0 = w (n - 1)`) encodes as
  `encode w = -w 0 + ∑_{i=1}^{d-1} w i * z^i`.
* Stepping forward gives `t * encode (step w) = encode w`, so `encode (step w) = t⁻¹ * encode w`,
  hence `encode (step^[k] v) = (t⁻¹)^(k - 1) * encode (step v)` for all `k ≥ 1`.
* Cubing in `PolyRing d` is the Frobenius map `(mkQ f)^3 = mkQ (expand 3 f)`, making right-to-left
  base-3 exponentiation (`powBase3`) require no squarings for the base updates.
-/

@[expose] public section

namespace Cats

open Polynomial Finset

/-! ### The quotient ring `R = (ZMod 3)[z] / (z^d + z + 1)` -/

/-- Modulus trinomial `Q_d(z) = z^d + z + 1`. -/
noncomputable def polyRingMod (d : ℕ) : Polynomial (ZMod 3) :=
  X ^ d + X + 1

lemma polyRingMod_eq_add (d : ℕ) :
    polyRingMod d = X ^ d + (X + 1) := by
  simp [polyRingMod, add_assoc]

private lemma degree_X_add_one_lt_X_pow {d : ℕ} (hd : 2 ≤ d) :
    ((X + 1 : Polynomial (ZMod 3))).degree < (X ^ d : Polynomial (ZMod 3)).degree := by
  rw [degree_X_pow]
  have h1 : (X : Polynomial (ZMod 3)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    rw [degree_X]; exact le_rfl
  have h2 : (1 : Polynomial (ZMod 3)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    rw [degree_one]
    exact WithBot.coe_le_coe.mpr (show 0 ≤ 1 by omega)
  have hlt : ((1 : ℕ) : WithBot ℕ) < ((d : ℕ) : WithBot ℕ) :=
    WithBot.coe_lt_coe.mpr (show 1 < d by omega)
  exact (degree_add_le _ _).trans_lt ((max_le h1 h2).trans_lt hlt)

/-- `polyRingMod d` is monic for every `d ≥ 2`. -/
theorem polyRingMod_monic {d : ℕ} (hd : 2 ≤ d) : (polyRingMod d).Monic := by
  rw [polyRingMod_eq_add]
  exact (monic_X_pow d).add_of_left (degree_X_add_one_lt_X_pow hd)

/-- `polyRingMod d` has degree `d` for every `d ≥ 2`. -/
theorem polyRingMod_natDegree {d : ℕ} (hd : 2 ≤ d) : (polyRingMod d).natDegree = d := by
  rw [polyRingMod_eq_add]
  rw [natDegree_add_eq_left_of_degree_lt (degree_X_add_one_lt_X_pow hd), natDegree_X_pow]

/-- The quotient ring `(ZMod 3)[z] / (z^d + z + 1)`. -/
abbrev PolyRing (d : ℕ) : Type :=
  Polynomial (ZMod 3) ⧸ Ideal.span ({polyRingMod d} : Set (Polynomial (ZMod 3)))

/-- Canonical quotient map `(ZMod 3)[z] →+* PolyRing d`. -/
noncomputable def mkQ (d : ℕ) : Polynomial (ZMod 3) →+* PolyRing d :=
  Ideal.Quotient.mk (Ideal.span ({polyRingMod d} : Set (Polynomial (ZMod 3))))

/-- The generator `z` in `PolyRing d`. -/
noncomputable def zVar (d : ℕ) : PolyRing d :=
  mkQ d X

/-- The backward-step multiplier `t = -z - z^2` in `PolyRing d`. -/
noncomputable def tElem (d : ℕ) : PolyRing d :=
  -zVar d - zVar d ^ 2

@[simp]
lemma mkQ_polyRingMod (d : ℕ) : mkQ d (polyRingMod d) = 0 := by
  unfold mkQ
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma zVar_pow_add_zVar_add_one (d : ℕ) : zVar d ^ d + zVar d + 1 = 0 := by
  have h := mkQ_polyRingMod d
  simpa [polyRingMod, zVar, map_add, map_pow, map_one] using h

lemma zVar_pow_eq (d : ℕ) : zVar d ^ d = -zVar d - 1 := by
  have h := zVar_pow_add_zVar_add_one d
  linear_combination h

lemma one_add_zVar_eq (d : ℕ) : 1 + zVar d = -(zVar d ^ d) := by
  have h := zVar_pow_add_zVar_add_one d
  linear_combination h

/-- Key simplification: `t = -z - z^2 = z^(d + 1)` in `PolyRing d`. -/
theorem tElem_eq_zVar_pow (d : ℕ) : tElem d = zVar d ^ (d + 1) := by
  calc
    tElem d = -zVar d * (1 + zVar d) := by unfold tElem; ring
    _ = -zVar d * -(zVar d ^ d) := by rw [one_add_zVar_eq]
    _ = zVar d ^ (d + 1) := by ring

/-- Explicit inverse of `z` in `PolyRing d`: `z⁻¹ = -(z^(d - 1) + 1)`. -/
noncomputable def zInv (d : ℕ) : PolyRing d :=
  -(zVar d ^ (d - 1) + 1)

theorem zVar_mul_zInv {d : ℕ} (hd : 1 ≤ d) : zVar d * zInv d = 1 := by
  unfold zInv
  have hpow : zVar d * zVar d ^ (d - 1) = zVar d ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  calc
    zVar d * -(zVar d ^ (d - 1) + 1) = -(zVar d * zVar d ^ (d - 1) + zVar d) := by ring
    _ = -(zVar d ^ d + zVar d) := by rw [hpow]
    _ = 1 := by linear_combination -(zVar_pow_add_zVar_add_one d)

theorem zInv_mul_zVar {d : ℕ} (hd : 1 ≤ d) : zInv d * zVar d = 1 := by
  rw [mul_comm, zVar_mul_zInv hd]

theorem isUnit_zVar {d : ℕ} (hd : 1 ≤ d) : IsUnit (zVar d) :=
  isUnit_iff_exists_inv.mpr ⟨zInv d, zVar_mul_zInv hd⟩

/-- Explicit inverse of `t` in `PolyRing d`: `t⁻¹ = (z⁻¹)^(d + 1)`. -/
noncomputable def tInv (d : ℕ) : PolyRing d :=
  zInv d ^ (d + 1)

theorem tElem_mul_tInv {d : ℕ} (hd : 1 ≤ d) : tElem d * tInv d = 1 := by
  rw [tElem_eq_zVar_pow, tInv, ← mul_pow, zVar_mul_zInv hd, one_pow]

theorem tInv_mul_tElem {d : ℕ} (hd : 1 ≤ d) : tInv d * tElem d = 1 := by
  rw [mul_comm, tElem_mul_tInv hd]

theorem isUnit_tElem {d : ℕ} (hd : 1 ≤ d) : IsUnit (tElem d) :=
  isUnit_iff_exists_inv.mpr ⟨tInv d, tElem_mul_tInv hd⟩

/-! ### Closed-form polynomial for `t⁻¹` -/

/-- The explicit degree `< d` representative of `t⁻¹` used in `solution-polyring.cpp`:
* even `d`: `1, 2, 1, 2, …, 1, 0`
* odd  `d`: `0, 2, 1, 2, …, 1, 2, 2` -/
noncomputable def invTPoly (d : ℕ) : Polynomial (ZMod 3) :=
  if d % 2 = 0 then
    ∑ i ∈ range (d - 1), C ((-1 : ZMod 3) ^ i) * X ^ i
  else
    (∑ i ∈ Ico 1 (d - 1), C ((-1 : ZMod 3) ^ i) * X ^ i) - X ^ (d - 1)

private lemma one_add_mul_alt_geom {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    (1 + z) * ∑ i ∈ range m, (-1 : R) ^ i * z ^ i = 1 - (-z) ^ m := by
  have hsum : (∑ i ∈ range m, (-1 : R) ^ i * z ^ i) = ∑ i ∈ range m, (-z) ^ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow, neg_one_mul]
  rw [hsum]
  have hg := geom_sum_mul (-z) m
  linear_combination -hg

/-- The explicit polynomial `invTPoly d` represents `tInv d` in `PolyRing d` for every `d ≥ 2`. -/
theorem mkQ_invTPoly {d : ℕ} (hd : 2 ≤ d) : mkQ d (invTPoly d) = tInv d := by
  have hmul : tElem d * mkQ d (invTPoly d) = 1 := by
    have ht : tElem d = -zVar d * (1 + zVar d) := by unfold tElem; ring
    rw [ht, mul_assoc]
    have hinner : (1 + zVar d) * mkQ d (invTPoly d) = 1 + zVar d ^ (d - 1) := by
      unfold invTPoly
      split_ifs with heven
      · simp only [map_sum, map_mul, map_pow, map_neg, map_one]
        change (1 + zVar d) * ∑ i ∈ range (d - 1), (-1 : PolyRing d) ^ i * zVar d ^ i = _
        rw [one_add_mul_alt_geom]
        have hodd : Odd (d - 1) := by
          obtain ⟨k, hk⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
          exact ⟨k - 1, by omega⟩
        rw [hodd.neg_pow]
        ring
      · have hsplit :
            ∑ i ∈ range (d - 1), C ((-1 : ZMod 3) ^ i) * X ^ i =
              1 + ∑ i ∈ Ico 1 (d - 1), C ((-1 : ZMod 3) ^ i) * X ^ i := by
          have h0 : 0 ∈ range (d - 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ h0]
          simp only [pow_zero, map_one, mul_one]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
          omega
        have hIco :
            (∑ i ∈ Ico 1 (d - 1), C ((-1 : ZMod 3) ^ i) * X ^ i) - X ^ (d - 1) =
              (∑ i ∈ range (d - 1), C ((-1 : ZMod 3) ^ i) * X ^ i) - 1 - X ^ (d - 1) := by
          linear_combination -hsplit
        rw [hIco]
        simp only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one]
        change (1 + zVar d) *
          ((∑ i ∈ range (d - 1), (-1 : PolyRing d) ^ i * zVar d ^ i) - 1 - zVar d ^ (d - 1)) = _
        rw [mul_sub, mul_sub, one_add_mul_alt_geom]
        have heven' : Even (d - 1) := by
          obtain ⟨k, hk⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
          exact ⟨k, by omega⟩
        rw [heven'.neg_pow]
        have hpow : zVar d * zVar d ^ (d - 1) = zVar d ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hchar : (3 : PolyRing d) = 0 := by
          calc
            (3 : PolyRing d) = mkQ d (C (3 : ZMod 3)) := by rw [map_ofNat, map_ofNat]
            _ = mkQ d (C 0) := by rw [show (3 : ZMod 3) = 0 by decide]
            _ = 0 := by simp
        linear_combination -(zVar_pow_add_zVar_add_one d) - zVar d ^ (d - 1) * hchar - hpow
    rw [hinner]
    have hpow : zVar d * zVar d ^ (d - 1) = zVar d ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linear_combination -(zVar_pow_add_zVar_add_one d) - hpow
  calc
    mkQ d (invTPoly d) = tInv d * (tElem d * mkQ d (invTPoly d)) := by
      rw [← mul_assoc, tInv_mul_tElem (by omega), one_mul]
    _ = tInv d := by rw [hmul, mul_one]

/-! ### Encoding, decoding, and the step identity `t * encode w' = encode w` -/

/-- Polynomial encoding of a state `w : Fin n → ZMod 3`:
`-w 0 + ∑_{i=1}^{n-2} w i * X^i`. -/
noncomputable def encodePoly {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 3) :
    Polynomial (ZMod 3) :=
  C (-w ⟨0, by omega⟩) +
    ∑ i ∈ Ico 1 (n - 1), if hi : i < n then C (w ⟨i, hi⟩) * X ^ i else 0

lemma coeff_encodePoly_zero {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 3) :
    (encodePoly hn w).coeff 0 = -w ⟨0, by omega⟩ := by
  unfold encodePoly
  rw [coeff_add, coeff_C_zero, finsetSum_coeff]
  have hzero : ∑ i ∈ Ico 1 (n - 1),
      (if hi : i < n then C (w ⟨i, hi⟩) * X ^ i else 0).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have hin : i < n := by omega
    simp [hin, coeff_X_pow, show 0 ≠ i by omega]
  rw [hzero, add_zero]

lemma coeff_encodePoly_mid {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 3)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n - 1) :
    (encodePoly hn w).coeff k = w ⟨k, by omega⟩ := by
  unfold encodePoly
  rw [coeff_add, coeff_C, finsetSum_coeff]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single k]
  · have hkn : k < n := by omega
    simp [hkn, coeff_X_pow]
  · intro i hi hne
    rw [Finset.mem_Ico] at hi
    have hin : i < n := by omega
    simp [hin, coeff_X_pow, Ne.symm hne]
  · intro hnot
    exact absurd (Finset.mem_Ico.mpr ⟨hk1, hk2⟩) hnot

lemma coeff_encodePoly_ge {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 3)
    (k : ℕ) (hk : n - 1 ≤ k) :
    (encodePoly hn w).coeff k = 0 := by
  unfold encodePoly
  rw [coeff_add, coeff_C, finsetSum_coeff]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  have hin : i < n := by omega
  simp [hin, coeff_X_pow, show k ≠ i by omega]

lemma natDegree_encodePoly_lt {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ZMod 3) :
    (encodePoly (by omega) w).natDegree < n - 1 := by
  by_cases h0 : encodePoly (by omega) w = 0
  · simp [h0]; omega
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro k hk
    exact coeff_encodePoly_ge (by omega) w k hk

/-- Encoding of a state `w : Fin n → ZMod 3` into `PolyRing (n - 1)`. -/
noncomputable def encode {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 3) : PolyRing (n - 1) :=
  mkQ (n - 1) (encodePoly hn w)

/-- Decode a polynomial back to a state with `w 0 = w (n - 1)`. -/
noncomputable def decodePoly {n : ℕ} (_hn : 2 ≤ n) (p : Polynomial (ZMod 3)) : Fin n → ZMod 3 :=
  fun i =>
    if i.val = 0 ∨ i.val = n - 1 then -(p.coeff 0)
    else p.coeff i.val

/-- `decodePoly` is a left inverse to `encodePoly` on states satisfying `w 0 = w (n - 1)`. -/
theorem decodePoly_encodePoly {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ZMod 3)
    (hw : w ⟨0, by omega⟩ = w ⟨n - 1, by omega⟩) :
    decodePoly hn (encodePoly hn w) = w := by
  funext ⟨i, hi⟩
  unfold decodePoly
  dsimp
  split_ifs with h0
  · rw [coeff_encodePoly_zero, neg_neg]
    rcases h0 with rfl | hlast
    · rfl
    · rw [hw]
      congr 1
      exact Fin.ext hlast.symm
  · exact coeff_encodePoly_mid hn w i (by omega) (by omega)

/-- Uniqueness of degree-`< d` representatives in `PolyRing d`. -/
theorem eq_of_mkQ_eq_of_natDegree_lt {d : ℕ} (hd : 2 ≤ d)
    {p q : Polynomial (ZMod 3)} (hp : p.natDegree < d) (hq : q.natDegree < d)
    (h : mkQ d p = mkQ d q) : p = q := by
  have hmem : p - q ∈ Ideal.span ({polyRingMod d} : Set (Polynomial (ZMod 3))) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mkQ d (p - q) = 0
    rw [map_sub, h, sub_self]
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨g, hg⟩
  by_contra hne
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hg
    exact hne (sub_eq_zero.mp hg)
  have hdeg_eq : (p - q).natDegree = (polyRingMod d).natDegree + g.natDegree := by
    rw [hg, (polyRingMod_monic hd).natDegree_mul' hg0]
  rw [polyRingMod_natDegree hd] at hdeg_eq
  have hlt : (p - q).natDegree < d := by
    calc
      (p - q).natDegree ≤ max p.natDegree q.natDegree := natDegree_sub_le p q
      _ < d := max_lt hp hq
  omega

/-- Exact polynomial identity underlying `t * encode (step w) = encode w` for all `n ≥ 4`:
`(-X - X^2) * encodePoly (step w) - encodePoly w = (-c_{n-2} * X + w_0) * (X^{n-1} + X + 1)`. -/
theorem poly_step_identity {n : ℕ} (hn : 4 ≤ n) (w : Fin n → ZMod 3)
    (hw : w ⟨0, by omega⟩ = w ⟨n - 1, by omega⟩) :
    (-X - X ^ 2) * encodePoly (by omega) (step (by omega) w) - encodePoly (by omega) w =
      (C (-talkVal (by omega) w (n - 2)) * X + C (w ⟨0, by omega⟩)) * polyRingMod (n - 1) := by
  set d := n - 1
  set w' := step (by omega) w
  set c := talkVal (by omega) w
  have hc0 : c 0 = -(w ⟨0, by omega⟩ + w ⟨1, by omega⟩) := talkVal_zero (by omega) w
  have hclast : c (n - 1) = -(c (n - 2) + c 0) := talkVal_last_first_step (by omega) w
  have hw'0 : w' ⟨0, by omega⟩ = c (n - 1) := step_zero (by omega) w
  have hw'pos : ∀ i : ℕ, 1 ≤ i → (hi : i < n) → w' ⟨i, hi⟩ = c i :=
    fun i hi1 hi2 => step_of_pos (by omega) w i hi1 hi2
  ext k
  have hlhs :
      ((-X - X ^ 2) * encodePoly (by omega) w' - encodePoly (by omega) w).coeff k =
        -(if 1 ≤ k then (encodePoly (by omega) w').coeff (k - 1) else 0) -
        (if 2 ≤ k then (encodePoly (by omega) w').coeff (k - 2) else 0) -
        (encodePoly (by omega) w).coeff k := by
    rw [sub_mul, neg_mul, coeff_sub, coeff_sub, coeff_neg]
    have hX1 : (X * encodePoly (by omega) w').coeff k =
        if 1 ≤ k then (encodePoly (by omega) w').coeff (k - 1) else 0 := by
      simpa [pow_one] using coeff_X_pow_mul' (encodePoly (by omega) w') 1 k
    have hX2 : (X ^ 2 * encodePoly (by omega) w').coeff k =
        if 2 ≤ k then (encodePoly (by omega) w').coeff (k - 2) else 0 :=
      coeff_X_pow_mul' (encodePoly (by omega) w') 2 k
    rw [hX1, hX2]
  have hrhs :
      ((C (-c (n - 2)) * X + C (w ⟨0, by omega⟩)) * polyRingMod d).coeff k =
        (-c (n - 2)) * ((if k = d + 1 then 1 else 0) + (if k = 2 then 1 else 0) +
            (if k = 1 then 1 else 0)) +
          w ⟨0, by omega⟩ * ((if k = d then 1 else 0) + (if k = 1 then 1 else 0) +
            (if k = 0 then 1 else 0)) := by
    have hpoly :
        (C (-c (n - 2)) * X + C (w ⟨0, by omega⟩)) * polyRingMod d =
          C (-c (n - 2)) * (X ^ (d + 1) + X ^ 2 + X) +
            C (w ⟨0, by omega⟩) * (X ^ d + X + 1) := by
      unfold polyRingMod
      ring
    rw [hpoly, coeff_add, coeff_C_mul, coeff_C_mul]
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  rw [hlhs, hrhs]
  by_cases hk0 : k = 0
  · subst hk0
    have h0d : (0 : ℕ) ≠ d := by omega
    have h0d1 : (0 : ℕ) ≠ d + 1 := by omega
    simp only [show ¬ 1 ≤ (0 : ℕ) by omega, show ¬ 2 ≤ (0 : ℕ) by omega, ↓reduceIte,
      coeff_encodePoly_zero, h0d, h0d1, Nat.zero_ne_one, OfNat.zero_ne_ofNat]
    ring
  · by_cases hk1 : k = 1
    · subst hk1
      have h1d : (1 : ℕ) ≠ d := by omega
      have h1d1 : (1 : ℕ) ≠ d + 1 := by omega
      simp only [le_refl, Nat.sub_self, show ¬ 2 ≤ (1 : ℕ) by omega, ↓reduceIte,
        coeff_encodePoly_zero, coeff_encodePoly_mid (by omega) w 1 (by omega) (by omega),
        hw'0, h1d, h1d1, OfNat.one_ne_ofNat, one_ne_zero]
      linear_combination hclast - hc0
    · by_cases hk2 : k = 2
      · subst hk2
        have hmid1 : c 1 = -(c 0 + w ⟨2, by omega⟩) :=
          talkVal_first_step (by omega) w 1 (by omega) (by omega)
        have h2d : (2 : ℕ) ≠ d := by omega
        have h2d1 : (2 : ℕ) ≠ d + 1 := by omega
        simp only [Nat.one_le_ofNat, le_refl, Nat.reduceSub, Nat.sub_self, ↓reduceIte,
          coeff_encodePoly_zero,
          coeff_encodePoly_mid (by omega) w' 1 (by omega) (by omega),
          coeff_encodePoly_mid (by omega) w 2 (by omega) (by omega),
          hw'0, hw'pos 1 (by omega) (by omega), h2d, h2d1, OfNat.ofNat_ne_one,
          OfNat.ofNat_ne_zero]
        linear_combination hclast - hmid1
      · by_cases hkd : k < d
        · have hmid : c (k - 1) = -(c (k - 2) + w ⟨k, by omega⟩) := by
            have h := talkVal_first_step (by omega) w (k - 1) (by omega) (by omega)
            have hsub : k - 1 - 1 = k - 2 := by omega
            have hfin : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hsub, hfin] at h
            exact h
          have hkd1 : k ≠ d + 1 := by omega
          have hkd0 : k ≠ d := by omega
          simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, ↓reduceIte,
            coeff_encodePoly_mid (by omega) w' (k - 1) (by omega) (by omega),
            coeff_encodePoly_mid (by omega) w' (k - 2) (by omega) (by omega),
            coeff_encodePoly_mid (by omega) w k (by omega) (by omega),
            hw'pos (k - 1) (by omega) (by omega), hw'pos (k - 2) (by omega) (by omega),
            hk0, hk1, hk2, hkd0, hkd1]
          linear_combination -hmid
        · by_cases hkeqd : k = d
          · subst hkeqd
            have hmid : c (n - 2) = -(c (n - 3) + w ⟨n - 1, by omega⟩) := by
              have h := talkVal_first_step (by omega) w (n - 2) (by omega) (by omega)
              have hsub : n - 2 - 1 = n - 3 := by omega
              have hfin : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hsub, hfin] at h
              exact h
            have hdd1 : d ≠ d + 1 := by omega
            have hsub1 : d - 1 = n - 2 := by omega
            have hsub2 : d - 2 = n - 3 := by omega
            simp only [show 1 ≤ d by omega, show 2 ≤ d by omega, ↓reduceIte,
              hsub1, hsub2, hk0, hk1, hk2, hdd1,
              coeff_encodePoly_mid (by omega) w' (n - 2) (by omega) (by omega),
              coeff_encodePoly_mid (by omega) w' (n - 3) (by omega) (by omega),
              coeff_encodePoly_ge (by omega) w d (le_refl d),
              hw'pos (n - 2) (by omega) (by omega), hw'pos (n - 3) (by omega) (by omega)]
            linear_combination -hmid - hw
          · by_cases hkd1 : k = d + 1
            · subst hkd1
              have hsub1 : d + 1 - 1 = d := by omega
              have hsub2 : d + 1 - 2 = n - 2 := by omega
              have hne_d : d + 1 ≠ d := by omega
              simp only [show 1 ≤ d + 1 by omega, show 2 ≤ d + 1 by omega, ↓reduceIte,
                hsub1, hsub2, hk0, hk1, hk2, hne_d,
                coeff_encodePoly_ge (by omega) w' d (le_refl d),
                coeff_encodePoly_mid (by omega) w' (n - 2) (by omega) (by omega),
                coeff_encodePoly_ge (by omega) w (d + 1) (by omega),
                hw'pos (n - 2) (by omega) (by omega)]
              ring
            · simp only [show 1 ≤ k by omega, show 2 ≤ k by omega, ↓reduceIte,
                coeff_encodePoly_ge (by omega) w' (k - 1) (by omega),
                coeff_encodePoly_ge (by omega) w' (k - 2) (by omega),
                coeff_encodePoly_ge (by omega) w k (by omega),
                hk0, hk1, hk2, hkeqd, hkd1]
              ring

/-- Fundamental ring relation: for every `n ≥ 3` and every state `w` with `w 0 = w (n - 1)`,
`t * encode (step w) = encode w` in `PolyRing (n - 1)`. -/
theorem tElem_mul_encode_step {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ZMod 3)
    (hw : w ⟨0, by omega⟩ = w ⟨n - 1, by omega⟩) :
    tElem (n - 1) * encode (by omega) (step (by omega) w) = encode (by omega) w := by
  by_cases hn3 : n = 3
  · subst hn3
    have hfix : step (by omega) w = w := step_eq_self_of_eq_three w hw
    rw [hfix]
    have ht1 : tElem 2 = 1 := by
      unfold tElem
      linear_combination -(zVar_pow_add_zVar_add_one 2)
    change tElem 2 * encode (by omega) w = encode (by omega) w
    rw [ht1, one_mul]
  · have hn4 : 4 ≤ n := by omega
    have hid := congrArg (mkQ (n - 1)) (poly_step_identity hn4 w hw)
    simp only [map_sub, map_mul, map_neg, map_pow, mkQ_polyRingMod, mul_zero] at hid
    change tElem (n - 1) * encode (by omega) (step (by omega) w) - encode (by omega) w = 0 at hid
    exact sub_eq_zero.mp hid

/-- Stepping forward is multiplication by `t⁻¹` in `PolyRing (n - 1)`. -/
theorem encode_step {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ZMod 3)
    (hw : w ⟨0, by omega⟩ = w ⟨n - 1, by omega⟩) :
    encode (by omega) (step (by omega) w) = tInv (n - 1) * encode (by omega) w := by
  calc
    encode (by omega) (step (by omega) w)
      = tInv (n - 1) * (tElem (n - 1) * encode (by omega) (step (by omega) w)) := by
        rw [← mul_assoc, tInv_mul_tElem (by omega), one_mul]
    _ = tInv (n - 1) * encode (by omega) w := by rw [tElem_mul_encode_step hn w hw]

/-- Multi-step formula: after `k ≥ 1` steps, the encoded state is
`t⁻¹ ^ (k - 1) * encode (step v)`. -/
theorem encode_step_iter {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ZMod 3)
    (k : ℕ) (hk : 1 ≤ k) :
    encode (by omega) ((step (by omega))^[k] v) =
      tInv (n - 1) ^ (k - 1) * encode (by omega) (step (by omega) v) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', encode_step hn]
    · rw [ih, pow_succ', mul_assoc]
    · rw [Function.iterate_succ_apply']
      exact step_zero_eq_last (by omega) _

/-- End-to-end correctness of the polynomial-ring algorithm (`solution-polyring.cpp`):
if `p` has degree `< n - 1` and `mkQ (n - 1) p = tInv (n - 1) ^ (k - 1) * encode (step v)`,
then `decodePoly p = step^[k] v`. -/
theorem polyring_solution_correct {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ZMod 3)
    (k : ℕ) (hk : 1 ≤ k) {p : Polynomial (ZMod 3)} (hp : p.natDegree < n - 1)
    (hrep : mkQ (n - 1) p = tInv (n - 1) ^ (k - 1) * encode (by omega) (step (by omega) v)) :
    decodePoly (by omega) p = (step (by omega))^[k] v := by
  have heq : mkQ (n - 1) p = mkQ (n - 1) (encodePoly (by omega) ((step (by omega))^[k] v)) := by
    rw [hrep]
    exact (encode_step_iter hn v k hk).symm
  have hpoly : p = encodePoly (by omega) ((step (by omega))^[k] v) :=
    eq_of_mkQ_eq_of_natDegree_lt (by omega) hp (natDegree_encodePoly_lt hn _) heq
  rw [hpoly]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact decodePoly_encodePoly (by omega) _ (step_zero_eq_last (by omega) _)

/-! ### Frobenius cubing and base-3 right-to-left exponentiation -/

/-- Frobenius map in `PolyRing d`: cubing lifts to `Polynomial.expand 3`. -/
theorem mkQ_pow_three (d : ℕ) (f : Polynomial (ZMod 3)) :
    (mkQ d f) ^ 3 = mkQ d (Polynomial.expand (ZMod 3) 3 f) := by
  rw [← map_pow, poly_pow_three_eq_expand]

/-- Right-to-left base-3 exponentiation using cubing for base updates
(matching `solution-polyring.cpp`). -/
def powBase3 {R : Type*} [CommRing R] (base : R) (e : ℕ) : R :=
  if e = 0 then 1
  else
    let factor := if e % 3 = 1 then base else if e % 3 = 2 then base * base else 1
    factor * powBase3 (base ^ 3) (e / 3)
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹e ≠ 0›) (by decide)

/-- Correctness of base-3 exponentiation: `powBase3 base e = base ^ e`. -/
theorem powBase3_eq {R : Type*} [CommRing R] (base : R) (e : ℕ) :
    powBase3 base e = base ^ e := by
  induction e using Nat.strong_induction_on generalizing base with
  | ind e ih =>
    rw [powBase3]
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hlt : e / 3 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 3) hlt (base ^ 3), ← pow_mul]
      have hfac : (if e % 3 = 1 then base else if e % 3 = 2 then base * base else 1) =
          base ^ (e % 3) := by
        have hmod : e % 3 < 3 := Nat.mod_lt e (by decide)
        interval_cases h : e % 3 <;> simp [pow_two]
      rw [hfac, ← pow_add, Nat.add_comm, Nat.div_add_mod]

end Cats
