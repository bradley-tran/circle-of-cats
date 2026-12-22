module

public import Cats.Talks
public import Cats.PolyRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Ring Isomorphism Between the Polynomial-Ring and Pure-Recurrence Formulations

This file formalizes the bridge between `solution-polyring.cpp`, `solution-pure.cpp`,
and `solution-pure-avx2.cpp` (the sections *"The monomial was there all along"* and
*"Turning the polynomial around"* in `docs/article.md`):

* Define `TalkRing d := (ZMod 3)[X] ⧸ Ideal.span {X^d + X^{d-1} + 1}` with generator `x`.
* For every `d ≥ 2`, construct an explicit ring isomorphism
  `polyRingEquivTalkRing : PolyRing d ≃+* TalkRing d` sending `z ↦ x⁻¹` and `x ↦ z⁻¹`.
* Under this isomorphism, the forward step `t⁻¹` in `PolyRing d` maps directly to the
  monomial `x^(d + 1) = x^n` (`n` talks).
* Reversing `r = X^N %ₘ talkPoly d` yields `mkQ d (revPoly d r) = z^(d - 1) * z⁻¹^N`, and when
  `N ≥ d - 1` (e.g. `k ≥ 2`, `N = (k - 1) * n`), `mkQ d (revPoly d r) = z⁻¹^(N - (d - 1))`
  (the `z^(-M)` identity used in `solution-pure-avx2.cpp`).
-/

@[expose] public section

namespace Cats

open Polynomial Finset

/-! ### The quotient ring `TalkRing d = (ZMod 3)[x] / (x^d + x^{d-1} + 1)` -/

/-- The quotient ring `(ZMod 3)[x] / (x^d + x^{d-1} + 1)` of the talk recurrence. -/
abbrev TalkRing (d : ℕ) : Type :=
  Polynomial (ZMod 3) ⧸ Ideal.span ({talkPoly d} : Set (Polynomial (ZMod 3)))

/-- Canonical quotient map `(ZMod 3)[x] →+* TalkRing d`. -/
noncomputable def mkP (d : ℕ) : Polynomial (ZMod 3) →+* TalkRing d :=
  Ideal.Quotient.mk (Ideal.span ({talkPoly d} : Set (Polynomial (ZMod 3))))

/-- The generator `x` in `TalkRing d`. -/
noncomputable def xVar (d : ℕ) : TalkRing d :=
  mkP d X

@[simp]
lemma mkP_talkPoly (d : ℕ) : mkP d (talkPoly d) = 0 := by
  unfold mkP
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma xVar_pow_add_xVar_pow_add_one (d : ℕ) :
    xVar d ^ d + xVar d ^ (d - 1) + 1 = 0 := by
  have h := mkP_talkPoly d
  simpa [talkPoly, xVar, map_add, map_pow, map_one] using h

/-- Explicit inverse of `x` in `TalkRing d` (for `d ≥ 2`): `x⁻¹ = -(x^(d - 1) + x^(d - 2))`. -/
noncomputable def xInv (d : ℕ) : TalkRing d :=
  -(xVar d ^ (d - 1) + xVar d ^ (d - 2))

theorem xVar_mul_xInv {d : ℕ} (hd : 2 ≤ d) : xVar d * xInv d = 1 := by
  unfold xInv
  have hpow1 : xVar d * xVar d ^ (d - 1) = xVar d ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : xVar d * xVar d ^ (d - 2) = xVar d ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    xVar d * -(xVar d ^ (d - 1) + xVar d ^ (d - 2))
      = -(xVar d * xVar d ^ (d - 1) + xVar d * xVar d ^ (d - 2)) := by ring
    _ = -(xVar d ^ d + xVar d ^ (d - 1)) := by rw [hpow1, hpow2]
    _ = 1 := by linear_combination -(xVar_pow_add_xVar_pow_add_one d)

theorem xInv_mul_xVar {d : ℕ} (hd : 2 ≤ d) : xInv d * xVar d = 1 := by
  rw [mul_comm, xVar_mul_xInv hd]

theorem isUnit_xVar {d : ℕ} (hd : 2 ≤ d) : IsUnit (xVar d) :=
  isUnit_iff_exists_inv.mpr ⟨xInv d, xVar_mul_xInv hd⟩

/-! ### Explicit ring isomorphism `PolyRing d ≃+* TalkRing d` -/

private lemma xInv_satisfies_Q {d : ℕ} (hd : 2 ≤ d) :
    xInv d ^ d + xInv d + 1 = 0 := by
  have hmul : xVar d ^ d * (xInv d ^ d + xInv d + 1) = 0 := by
    have h1 : xVar d ^ d * xInv d ^ d = 1 := by
      rw [← mul_pow, xVar_mul_xInv hd, one_pow]
    have h2 : xVar d ^ d * xInv d = xVar d ^ (d - 1) := by
      have hpow : xVar d ^ d = xVar d ^ (d - 1) * xVar d := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow, mul_assoc, xVar_mul_xInv hd, mul_one]
    calc
      xVar d ^ d * (xInv d ^ d + xInv d + 1)
        = xVar d ^ d * xInv d ^ d + xVar d ^ d * xInv d + xVar d ^ d := by ring
      _ = 1 + xVar d ^ (d - 1) + xVar d ^ d := by rw [h1, h2]
      _ = xVar d ^ d + xVar d ^ (d - 1) + 1 := by ring
      _ = 0 := xVar_pow_add_xVar_pow_add_one d
  calc
    xInv d ^ d + xInv d + 1
      = (xInv d ^ d * xVar d ^ d) * (xInv d ^ d + xInv d + 1) := by
        rw [← mul_pow, xInv_mul_xVar hd, one_pow, one_mul]
    _ = xInv d ^ d * (xVar d ^ d * (xInv d ^ d + xInv d + 1)) := by ring
    _ = 0 := by rw [hmul, mul_zero]

private lemma zInv_satisfies_P {d : ℕ} (hd : 2 ≤ d) :
    zInv d ^ d + zInv d ^ (d - 1) + 1 = 0 := by
  have hmul : zVar d ^ d * (zInv d ^ d + zInv d ^ (d - 1) + 1) = 0 := by
    have h1 : zVar d ^ d * zInv d ^ d = 1 := by
      rw [← mul_pow, zVar_mul_zInv (by omega), one_pow]
    have h2 : zVar d ^ d * zInv d ^ (d - 1) = zVar d := by
      have hpow : zVar d ^ d = zVar d * zVar d ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow, mul_assoc, ← mul_pow, zVar_mul_zInv (by omega), one_pow, mul_one]
    calc
      zVar d ^ d * (zInv d ^ d + zInv d ^ (d - 1) + 1)
        = zVar d ^ d * zInv d ^ d + zVar d ^ d * zInv d ^ (d - 1) + zVar d ^ d := by ring
      _ = 1 + zVar d + zVar d ^ d := by rw [h1, h2]
      _ = zVar d ^ d + zVar d + 1 := by ring
      _ = 0 := zVar_pow_add_zVar_add_one d
  calc
    zInv d ^ d + zInv d ^ (d - 1) + 1
      = (zInv d ^ d * zVar d ^ d) * (zInv d ^ d + zInv d ^ (d - 1) + 1) := by
        rw [← mul_pow, zInv_mul_zVar (by omega), one_pow, one_mul]
    _ = zInv d ^ d * (zVar d ^ d * (zInv d ^ d + zInv d ^ (d - 1) + 1)) := by ring
    _ = 0 := by rw [hmul, mul_zero]

/-- Ring homomorphism `PolyRing d →+* TalkRing d` sending `z ↦ x⁻¹`. -/
noncomputable def polyRingToTalkRing {d : ℕ} (hd : 2 ≤ d) : PolyRing d →+* TalkRing d :=
  Ideal.Quotient.lift _
    (Polynomial.eval₂RingHom ((mkP d).comp C) (xInv d))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      simp only [map_mul, polyRingMod, map_add, map_pow, map_one, coe_eval₂RingHom, eval₂_X,
        xInv_satisfies_Q hd, zero_mul])

/-- Ring homomorphism `TalkRing d →+* PolyRing d` sending `x ↦ z⁻¹`. -/
noncomputable def talkRingToPolyRing {d : ℕ} (hd : 2 ≤ d) : TalkRing d →+* PolyRing d :=
  Ideal.Quotient.lift _
    (Polynomial.eval₂RingHom ((mkQ d).comp C) (zInv d))
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      simp only [map_mul, talkPoly, map_add, map_pow, map_one, coe_eval₂RingHom, eval₂_X,
        zInv_satisfies_P hd, zero_mul])

@[simp]
lemma polyRingToTalkRing_mkQ {d : ℕ} (hd : 2 ≤ d) (f : Polynomial (ZMod 3)) :
    polyRingToTalkRing hd (mkQ d f) = Polynomial.eval₂ ((mkP d).comp C) (xInv d) f := rfl

@[simp]
lemma talkRingToPolyRing_mkP {d : ℕ} (hd : 2 ≤ d) (f : Polynomial (ZMod 3)) :
    talkRingToPolyRing hd (mkP d f) = Polynomial.eval₂ ((mkQ d).comp C) (zInv d) f := rfl

@[simp]
lemma polyRingToTalkRing_zVar {d : ℕ} (hd : 2 ≤ d) :
    polyRingToTalkRing hd (zVar d) = xInv d := by
  simp [zVar]

@[simp]
lemma talkRingToPolyRing_xVar {d : ℕ} (hd : 2 ≤ d) :
    talkRingToPolyRing hd (xVar d) = zInv d := by
  simp [xVar]

@[simp]
lemma polyRingToTalkRing_zInv {d : ℕ} (hd : 2 ≤ d) :
    polyRingToTalkRing hd (zInv d) = xVar d := by
  have h := congrArg (polyRingToTalkRing hd) (zVar_mul_zInv (by omega : 1 ≤ d))
  rw [map_mul, map_one, polyRingToTalkRing_zVar] at h
  calc
    polyRingToTalkRing hd (zInv d)
      = xVar d * (xInv d * polyRingToTalkRing hd (zInv d)) := by
        rw [← mul_assoc, xVar_mul_xInv hd, one_mul]
    _ = xVar d := by rw [h, mul_one]

@[simp]
lemma talkRingToPolyRing_xInv {d : ℕ} (hd : 2 ≤ d) :
    talkRingToPolyRing hd (xInv d) = zVar d := by
  have h := congrArg (talkRingToPolyRing hd) (xVar_mul_xInv hd)
  rw [map_mul, map_one, talkRingToPolyRing_xVar] at h
  calc
    talkRingToPolyRing hd (xInv d)
      = zVar d * (zInv d * talkRingToPolyRing hd (xInv d)) := by
        rw [← mul_assoc, zVar_mul_zInv (by omega), one_mul]
    _ = zVar d := by rw [h, mul_one]

/-- The ring isomorphism `PolyRing d ≃+* TalkRing d` (`z ↔ x⁻¹`) for every `d ≥ 2`. -/
noncomputable def polyRingEquivTalkRing {d : ℕ} (hd : 2 ≤ d) : PolyRing d ≃+* TalkRing d where
  toFun := polyRingToTalkRing hd
  invFun := talkRingToPolyRing hd
  left_inv a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    change talkRingToPolyRing hd (polyRingToTalkRing hd (mkQ d f)) = mkQ d f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | monomial m c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      change talkRingToPolyRing hd (polyRingToTalkRing hd (mkQ d (C c))) *
          talkRingToPolyRing hd (polyRingToTalkRing hd (zVar d)) ^ m =
        mkQ d (C c) * zVar d ^ m
      rw [polyRingToTalkRing_zVar, talkRingToPolyRing_xInv]
      congr 1
      simp [polyRingToTalkRing_mkQ, talkRingToPolyRing_mkP]
  right_inv b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    change polyRingToTalkRing hd (talkRingToPolyRing hd (mkP d f)) = mkP d f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | monomial m c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      change polyRingToTalkRing hd (talkRingToPolyRing hd (mkP d (C c))) *
          polyRingToTalkRing hd (talkRingToPolyRing hd (xVar d)) ^ m =
        mkP d (C c) * xVar d ^ m
      rw [talkRingToPolyRing_xVar, polyRingToTalkRing_zInv]
      congr 1
      simp [polyRingToTalkRing_mkQ, talkRingToPolyRing_mkP]
  map_mul' := map_mul (polyRingToTalkRing hd)
  map_add' := map_add (polyRingToTalkRing hd)

/-- Under `PolyRing d ≃+* TalkRing d`, the backward step `t = z^(d+1)` maps to `x⁻¹^(d+1)`. -/
theorem polyRingEquivTalkRing_tElem {d : ℕ} (hd : 2 ≤ d) :
    polyRingEquivTalkRing hd (tElem d) = xInv d ^ (d + 1) := by
  rw [tElem_eq_zVar_pow, map_pow]
  exact congrArg (· ^ (d + 1)) (polyRingToTalkRing_zVar hd)

/-- "The monomial was there all along": under `PolyRing d ≃+* TalkRing d`, the forward step
`t⁻¹` in `PolyRing d` is literally `x^(d + 1) = x^n` (`n` consecutive talks). -/
theorem polyRingEquivTalkRing_tInv {d : ℕ} (hd : 2 ≤ d) :
    polyRingEquivTalkRing hd (tInv d) = xVar d ^ (d + 1) := by
  unfold tInv
  rw [map_pow]
  exact congrArg (· ^ (d + 1)) (polyRingToTalkRing_zInv hd)

/-! ### Reversed-basis identity `rev r(z) = z^(d-1) * r(z⁻¹) = z^(-M)` -/

/-- Reversing a polynomial `r` of degree `< d` corresponds in `PolyRing d` to multiplying
the pullback of `mkP d r` by `z^(d - 1)`. -/
theorem mkQ_revPoly_eq {d : ℕ} (hd : 2 ≤ d) {r : Polynomial (ZMod 3)}
    (hr : r.natDegree < d ∨ r = 0) :
    mkQ d (revPoly d r) = zVar d ^ (d - 1) * (polyRingEquivTalkRing hd).symm (mkP d r) := by
  have hr_sum : r = ∑ j ∈ range d, C (r.coeff j) * X ^ j := by
    rcases hr with hlt | rfl
    · conv_lhs => rw [as_sum_range' r d hlt]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial]
    · simp
  have hrhs : (polyRingEquivTalkRing hd).symm (mkP d r) =
      ∑ j ∈ range d, mkQ d (C (r.coeff j)) * zInv d ^ j := by
    conv_lhs => rw [hr_sum]
    change talkRingToPolyRing hd (mkP d (∑ j ∈ range d, C (r.coeff j) * X ^ j)) = _
    simp only [map_sum, map_mul, map_pow, talkRingToPolyRing_mkP, eval₂_C, eval₂_X,
      RingHom.comp_apply]
  rw [hrhs, Finset.mul_sum]
  unfold revPoly
  simp only [map_sum, map_mul, map_pow]
  change ∑ i ∈ range d, mkQ d (C (r.coeff (d - 1 - i))) * zVar d ^ i =
    ∑ j ∈ range d, zVar d ^ (d - 1) * (mkQ d (C (r.coeff j)) * zInv d ^ j)
  refine Finset.sum_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨d - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hpow : zVar d ^ (d - 1) * zInv d ^ (d - 1 - i) = zVar d ^ i := by
      have hsplit : zVar d ^ (d - 1) = zVar d ^ i * zVar d ^ (d - 1 - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, mul_assoc, ← mul_pow, zVar_mul_zInv (by omega), one_pow, mul_one]
    calc
      mkQ d (C (r.coeff (d - 1 - i))) * zVar d ^ i
        = mkQ d (C (r.coeff (d - 1 - i))) * (zVar d ^ (d - 1) * zInv d ^ (d - 1 - i)) := by
          rw [hpow]
      _ = zVar d ^ (d - 1) * (mkQ d (C (r.coeff (d - 1 - i))) * zInv d ^ (d - 1 - i)) := by
          ring

/-- "Turning the polynomial around" (`solution-pure-avx2.cpp`):
if `r = X^N %ₘ talkPoly d` and `N ≥ d - 1`, then the reversed polynomial `revPoly d r`
represents `z⁻¹ ^ (N - (d - 1))` directly in `PolyRing d`. -/
theorem mkQ_revPoly_modByMonic_eq {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : d - 1 ≤ N) :
    mkQ d (revPoly d ((X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly d)) =
      zInv d ^ (N - (d - 1)) := by
  set r := (X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly d
  have hmonic : (talkPoly d).Monic := talkPoly_monic (by omega)
  have hr_deg : r.natDegree < d ∨ r = 0 := by
    by_cases hr0 : r = 0
    · exact Or.inr hr0
    · left
      have h := natDegree_modByMonic_lt (X ^ N : Polynomial (ZMod 3)) hmonic
        (by
          intro h1
          have hnd : (talkPoly d).natDegree = 0 := by rw [h1, natDegree_one]
          rw [talkPoly_natDegree (by omega)] at hnd
          omega)
      rwa [talkPoly_natDegree (by omega)] at h
  have hmkP : mkP d r = xVar d ^ N := by
    have hdiv : r + talkPoly d * ((X ^ N : Polynomial (ZMod 3)) /ₘ talkPoly d) = X ^ N :=
      modByMonic_add_div (X ^ N) (talkPoly d)
    have h := congrArg (mkP d) hdiv
    simp only [map_add, map_mul, map_pow, mkP_talkPoly, zero_mul, add_zero] at h
    exact h
  rw [mkQ_revPoly_eq hd hr_deg, hmkP]
  change zVar d ^ (d - 1) * talkRingToPolyRing hd (xVar d ^ N) = zInv d ^ (N - (d - 1))
  rw [map_pow, talkRingToPolyRing_xVar]
  have hsplit : zInv d ^ N = zInv d ^ (d - 1) * zInv d ^ (N - (d - 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, ← mul_assoc, ← mul_pow, zVar_mul_zInv (by omega), one_pow, one_mul]

end Cats
