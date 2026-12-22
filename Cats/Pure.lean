import Cats.Talks
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination

/-!
# The pure solution

`solve` follows `solutions/solution-pure.cpp` stage by stage, and `solve_eq_run` proves that it
returns the colors after `k` steps:

1. `firstTalks` computes the first `2d` talks, where `d = n - 1`;
2. `powX` computes `r = x ^ N mod x^d + x^(d-1) + 1` with `N = (k-1)n`, by Horner's rule on the
   base-3 digits of `N`. Each digit is a free Frobenius cube and shift (`scatter`) followed by
   an in-place reduction (`reduce`);
3. one cyclic convolution modulo `998244353` combines the two.

The number theoretic transform is the only thing not modelled: `cyclicConv` is what it computes,
written as a plain sum.
-/

namespace Cats

open Polynomial Finset

/-! ### The algorithm -/

/-- The results of the first `m` talks, given the starting colors `v` of `d + 1` cats. -/
def firstTalks (d : ℕ) (v : Array (ZMod 3)) : ℕ → Array (ZMod 3)
  | 0 => #[]
  | 1 => #[mixZ (v.getD 0 0) (v.getD 1 0)]
  | p + 2 =>
    let t := firstTalks d v (p + 1)
    t.push (mixZ (t.getD p 0) (if p + 1 < d then v.getD (p + 2) 0 else t.getD (p + 1 - d) 0))

/-- Remove the top coefficient `c x^m`, using `x^m = -x^(m-1) - x^(m-d)`. -/
def foldTop (d : ℕ) (f : Array (ZMod 3)) : Array (ZMod 3) :=
  let c := f.getD (f.size - 1) 0
  (f.pop.modify (f.size - 2) (· - c)).modify (f.size - 1 - d) (· - c)

theorem size_foldTop (d : ℕ) (f : Array (ZMod 3)) : (foldTop d f).size = f.size - 1 := by
  simp [foldTop]

/-- Reduce modulo `x^d + x^(d-1) + 1`, from the top coefficient down. -/
def reduce (d : ℕ) (f : Array (ZMod 3)) : Array (ZMod 3) :=
  if d < f.size then reduce d (foldTop d f) else f
termination_by f.size
decreasing_by rw [size_foldTop]; omega

/-- The coefficients of `r(x)^3 * x^e = r(x^3) * x^e`, for a digit `e < 3`. -/
def scatter (d : ℕ) (r : Array (ZMod 3)) (e : ℕ) : Array (ZMod 3) :=
  Array.ofFn (n := 3 * d) fun i => if i.val % 3 = e then r.getD (i.val / 3) 0 else 0

/-- `x ^ N` modulo `x^d + x^(d-1) + 1`. Unfolding the recursion processes the base-3 digits of
`N` from the most significant one down. -/
def powX (d N : ℕ) : Array (ZMod 3) :=
  if N = 0 then Array.ofFn (n := d) fun i => if i.val = 0 then 1 else 0
  else reduce d (scatter d (powX d (N / 3)) (N % 3))
termination_by N
decreasing_by omega

/-- The prime the convolution works with. -/
def MOD : ℕ := 998244353

/-- Entry `m` of the cyclic convolution of length `L` modulo `M`: the specification of
"transform both, multiply pointwise, transform back". -/
def cyclicConv (M L : ℕ) (x y : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range L, x i * y ((m + L - i) % L)) % M

/-- Reversed `r`, padded with zeros. -/
def padRev (d : ℕ) (r : Array (ZMod 3)) (i : ℕ) : ℕ :=
  if i < d then (r.getD (d - 1 - i) 0).val else 0

/-- `a_j = s_(j+1)` for `j < 2d - 1`, padded with zeros. -/
def padTalks (d : ℕ) (t : Array (ZMod 3)) (j : ℕ) : ℕ :=
  if j < 2 * d - 1 then (t.getD (j + 1) 0).val else 0

/-- The colors of the cats after `k` steps, in `O(n log n + n log k)` operations when the
convolution is done with a fast transform. -/
def solve (k : ℕ) (cats : Array Color) : Array Color :=
  let n := cats.size
  if n ≤ 1 ∨ k = 0 then cats
  else
    let d := n - 1
    let t := firstTalks d (cats.map Color.toZMod) (2 * d)
    let r := powX d ((k - 1) * n)
    let L := 2 ^ Nat.clog 2 (2 * d - 1)
    let b := Array.ofFn (n := d) fun j =>
      Color.ofZMod (cyclicConv MOD L (padRev d r) (padTalks d t) (d - 1 + j.val) % 3 : ℕ)
    Array.ofFn (n := n) fun i => b.getD (if i.val = 0 then d - 1 else i.val - 1) .W

/-! ### Stage 1: the first talks -/

theorem size_firstTalks (d : ℕ) (v : Array (ZMod 3)) (m : ℕ) : (firstTalks d v m).size = m := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more p _ ih => simp [firstTalks, ih]

theorem getD_push {α : Type*} (t : Array α) (x y : α) (i : ℕ) :
    (t.push x).getD i y = if i = t.size then x else t.getD i y := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp

theorem getD_firstTalks {d : ℕ} (hd : 1 ≤ d) (v : Array (ZMod 3)) (m p : ℕ) (hp : p < m) :
    (firstTalks d v m).getD p 0 = out mixZ (fun i : Fin (d + 1) => v.getD i 0) p := by
  induction m using Nat.twoStepInduction generalizing p with
  | zero => omega
  | one =>
    obtain rfl : p = 0 := by omega
    have h1 : 1 % (d + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    simp [firstTalks, out_zero, cat, h1]
  | more q _ ih =>
    rw [firstTalks, getD_push, size_firstTalks]
    split
    · next h =>
      subst h
      rw [out_succ hd, ih q (by omega)]
      congr 1
      split
      · next h => simp [cat, Nat.mod_eq_of_lt (show q + 2 < d + 1 by omega)]
      · next h => exact ih _ (by omega)
    · next h => exact ih p (by omega)

/-! ### Stage 2: the power of `x` -/

section Val

variable {A : Type*} [CommRing A] [Algebra (ZMod 3) A] (x : A)

/-- The value at `x` of the polynomial with coefficients `f`. -/
def val (f : Array (ZMod 3)) : A :=
  ∑ i ∈ range f.size, algebraMap (ZMod 3) A (f.getD i 0) * x ^ i

theorem val_pop (f : Array (ZMod 3)) (h : 0 < f.size) :
    val x f = val x f.pop + algebraMap (ZMod 3) A (f.getD (f.size - 1) 0) * x ^ (f.size - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, f.size = m + 1 := ⟨f.size - 1, by omega⟩
  simp only [val, Array.size_pop, hm, Nat.add_sub_cancel, sum_range_succ]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have : i < m := mem_range.1 hi
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_pop,
    ite_eq_left (by omega)]

theorem val_modify (f : Array (ZMod 3)) (i : ℕ) (c : ZMod 3) (h : i < f.size) :
    val x (f.modify i (· - c)) = val x f - algebraMap (ZMod 3) A c * x ^ i := by
  have : ∀ j ∈ range f.size,
      algebraMap (ZMod 3) A ((f.modify i (· - c)).getD j 0) * x ^ j =
      algebraMap (ZMod 3) A (f.getD j 0) * x ^ j -
        if i = j then algebraMap (ZMod 3) A c * x ^ j else 0 := by
    intro j hj
    have hj : j < f.size := mem_range.1 hj
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    split
    · simp [hj, sub_mul]
    · simp
  simp only [val, Array.size_modify]
  rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_range.2 h)]

variable {x} {d : ℕ}

theorem val_foldTop (hd : 1 ≤ d) (hx : x ^ d + x ^ (d - 1) + 1 = 0) (f : Array (ZMod 3))
    (h : d < f.size) : val x (foldTop d f) = val x f := by
  obtain ⟨m, hm⟩ : ∃ m, f.size = m + d + 1 := ⟨f.size - d - 1, by omega⟩
  rw [foldTop, val_modify _ _ _ _ (by simp; omega), val_modify _ _ _ _ (by simp; omega),
    val_pop x f (by omega)]
  have e1 : f.size - 1 = m + d := by omega
  have e2 : f.size - 2 = m + (d - 1) := by omega
  have e3 : f.size - 1 - d = m := by omega
  rw [e3, e2, e1, pow_add, pow_add]
  linear_combination
    (-algebraMap (ZMod 3) A (f.getD (m + d) 0) * x ^ m) * hx

theorem val_reduce (hd : 1 ≤ d) (hx : x ^ d + x ^ (d - 1) + 1 = 0) (f : Array (ZMod 3)) :
    val x (reduce d f) = val x f := by
  induction f using reduce.induct (d := d) with
  | case1 f h ih => rw [reduce, ite_eq_left h, ih, val_foldTop hd hx f h]
  | case2 f h => rw [reduce, ite_eq_right h]

theorem size_reduce (f : Array (ZMod 3)) (h : d ≤ f.size) : (reduce d f).size = d := by
  induction f using reduce.induct (d := d) with
  | case1 f h' ih => rw [reduce, ite_eq_left h', ih (by rw [size_foldTop]; omega)]
  | case2 f h' => rw [reduce, ite_eq_right h']; omega

theorem cube_eq_self : ∀ a : ZMod 3, a ^ 3 = a := by decide

/-- Cubing a polynomial over `𝔽₃` only moves its coefficients. -/
theorem cube_sum (x : A) (m : ℕ) (c : ℕ → ZMod 3) :
    (∑ i ∈ range m, algebraMap (ZMod 3) A (c i) * x ^ i) ^ 3 =
      ∑ i ∈ range m, algebraMap (ZMod 3) A (c i) * x ^ (3 * i) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : CharP A 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) A).injective 3
  rw [sum_pow_char]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, cube_eq_self, ← pow_mul, mul_comm i 3]

omit [Algebra (ZMod 3) A] in
theorem sum_range_three_mul (m : ℕ) (g : ℕ → A) :
    ∑ i ∈ range (3 * m), g i = ∑ i ∈ range m, (g (3 * i) + g (3 * i + 1) + g (3 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring

theorem val_scatter (r : Array (ZMod 3)) (hr : r.size = d) (e : ℕ) (he : e < 3) :
    val x (scatter d r e) = val x r ^ 3 * x ^ e := by
  have hg : ∀ i ∈ range (3 * d), algebraMap (ZMod 3) A ((scatter d r e).getD i 0) * x ^ i =
      if i % 3 = e then algebraMap (ZMod 3) A (r.getD (i / 3) 0) * x ^ i else 0 := by
    intro i hi
    have hi : i < 3 * d := mem_range.1 hi
    have : (scatter d r e).getD i 0 = if i % 3 = e then r.getD (i / 3) 0 else 0 := by
      simp [scatter, hi]
    rw [this]
    split <;> simp
  have hs : (scatter d r e).size = 3 * d := by simp [scatter]
  rw [val, hs, sum_congr rfl hg, sum_range_three_mul, val, hr, cube_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h0 : 3 * i % 3 = 0 := by omega
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 2) % 3 = 2 := by omega
  have d0 : 3 * i / 3 = i := by omega
  have d1 : (3 * i + 1) / 3 = i := by omega
  have d2 : (3 * i + 2) / 3 = i := by omega
  rw [h0, h1, h2, d0, d1, d2]
  interval_cases e <;> simp [pow_add, mul_assoc]

theorem size_powX (N : ℕ) : (powX d N).size = d := by
  induction N using powX.induct with
  | case1 => rw [powX]; simp
  | case2 N h ih => rw [powX, ite_eq_right h]; exact size_reduce _ (by simp [scatter]; omega)

theorem val_powX (hd : 1 ≤ d) (hx : x ^ d + x ^ (d - 1) + 1 = 0) (N : ℕ) :
    val x (powX d N) = x ^ N := by
  induction N using powX.induct with
  | case1 =>
    have hg : ∀ i ∈ range d, algebraMap (ZMod 3) A ((powX d 0).getD i 0) * x ^ i =
        if i = 0 then 1 else 0 := by
      intro i hi
      have hi : i < d := mem_range.1 hi
      rw [powX]
      simp only [Array.getD_eq_getD_getElem?, ite_true, Array.getElem?_ofFn, hi]
      split <;> simp_all
    rw [val, size_powX, sum_congr rfl hg, sum_ite_eq', ite_eq_left (mem_range.2 (by omega)), pow_zero]
  | case2 N h ih =>
    rw [powX, ite_eq_right h, val_reduce hd hx, val_scatter _ (size_powX _) _ (Nat.mod_lt _ (by omega)),
      ih, ← pow_mul, ← pow_add]
    congr 1
    omega

end Val

/-! ### Jumping ahead in the recurrence -/

/-- The shift of a sequence by one place. -/
def shift : Module.End (ZMod 3) (ℕ → ZMod 3) := LinearMap.funLeft (ZMod 3) (ZMod 3) (· + 1)

theorem shift_pow (i : ℕ) (a : ℕ → ZMod 3) (j : ℕ) : (shift ^ i) a j = a (i + j) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ i) a (j + 1) = _
    rw [ih]; congr 1; omega

/-- If `r = x ^ N` modulo the characteristic polynomial of a recurrence, then `r` expresses term
`N + j` by the terms `j, …, j + d - 1`. -/
theorem jump {d : ℕ} (hd : 1 ≤ d) {a : ℕ → ZMod 3} (ha : ∀ j, a (d + j) = -(a (d - 1 + j) + a j))
    (N j : ℕ) : a (N + j) = ∑ i ∈ range d, (powX d N).getD i 0 * a (i + j) := by
  set P : (ZMod 3)[X] := X ^ d + X ^ (d - 1) + 1 with hP
  set p : (ZMod 3)[X] := ∑ i ∈ range d, C ((powX d N).getD i 0) * X ^ i with hp
  have hroot : AdjoinRoot.root P ^ d + AdjoinRoot.root P ^ (d - 1) + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := P)
    simpa [hP] using this
  have hv := val_powX hd hroot N
  rw [val, size_powX] at hv
  have hmk : AdjoinRoot.mk P (X ^ N) = AdjoinRoot.mk P p := by
    rw [map_pow, AdjoinRoot.mk_X, ← hv, hp, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.1 hmk
  have hPa : aeval shift P a = 0 := by
    funext j
    simp [hP, shift_pow, ha]
  have h0 : aeval shift (X ^ N - p) a = 0 := by
    rw [hq, mul_comm, map_mul, mul_apply_eq_comp, hPa, map_zero]
  have := congrFun h0 j
  simp only [hp, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, LinearMap.sub_apply,
    LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply, mul_apply_eq_comp, shift_pow,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

/-! ### Stage 3: the convolution -/

/-- Nothing that wraps around in the cyclic convolution lands on an entry that is read, and the
entries that are read are small enough to survive the reduction modulo `M`. -/
theorem cyclicConv_eq {d L M : ℕ} (hL : 2 * d - 1 ≤ L) (hM : 4 * d < M)
    (r t : Array (ZMod 3)) (j : ℕ) (hj : j < d) :
    ((cyclicConv M L (padRev d r) (padTalks d t) (d - 1 + j) % 3 : ℕ) : ZMod 3) =
      ∑ i ∈ range d, r.getD i 0 * t.getD (i + j + 1) 0 := by
  have hsum : ∑ i ∈ range L, padRev d r i * padTalks d t ((d - 1 + j + L - i) % L) =
      ∑ i ∈ range d, (r.getD i 0).val * (t.getD (i + j + 1) 0).val := by
    rw [← sum_range_reflect (fun i => (r.getD i 0).val * (t.getD (i + j + 1) 0).val)]
    rw [← sum_subset (range_mono (show d ≤ L by omega))]
    · refine sum_congr rfl fun i hi => ?_
      have hi : i < d := mem_range.1 hi
      have e : (d - 1 + j + L - i) % L = d - 1 - i + j := by
        rw [show d - 1 + j + L - i = d - 1 - i + j + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [e, padRev, padTalks, ite_eq_left hi, ite_eq_left (by omega)]
    · intro i _ hi
      rw [padRev, ite_eq_right (by simpa using hi), Nat.zero_mul]
  have hle : ∑ i ∈ range d, (r.getD i 0).val * (t.getD (i + j + 1) 0).val ≤ 4 * d := by
    calc _ ≤ ∑ _i ∈ range d, 4 := sum_le_sum fun i _ => by
          have h1 := ZMod.val_lt (r.getD i 0)
          have h2 := ZMod.val_lt (t.getD (i + j + 1) 0)
          exact Nat.mul_le_mul (show _ ≤ 2 by omega) (show _ ≤ 2 by omega)
      _ = 4 * d := by simp [mul_comm]
  rw [cyclicConv, hsum, Nat.mod_eq_of_lt (hle.trans_lt hM)]
  simp

/-! ### Correctness -/

theorem toZMod_run (k : ℕ) {n : ℕ} (s : Fin n → Color) (i : Fin n) :
    (run k s i).toZMod = (step mixZ)^[k] (Color.toZMod ∘ s) i :=
  congrFun (comp_iterate_step (mix' := mixZ) Color.toZMod_meet k s) i

theorem run_of_le_one {n : ℕ} (hn : n ≤ 1) (k : ℕ) (s : Fin n → Color) : run k s = s := by
  have h : step Color.meet s = s := by
    interval_cases n
    · exact Subsingleton.elim _ _
    · funext i
      obtain rfl := Subsingleton.elim i 0
      have : next (0 : Fin 1) = 0 := Subsingleton.elim _ _
      simp [step, List.finRange_succ, talk, this, Color.meet_self]
  exact Function.iterate_fixed h k

/-- **Correctness of the pure solution**, for every number of cats for which the convolution
modulo `998244353` is exact. -/
theorem solve_eq_run (k : ℕ) (cats : Array Color) (h : 4 * (cats.size - 1) < MOD) :
    solve k cats = Array.ofFn (run k fun i : Fin cats.size => cats[i]) := by
  unfold solve
  dsimp only
  split_ifs with h0
  · have : run k (fun i : Fin cats.size => cats[i]) = fun i => cats[i] := by
      rcases h0 with h0 | rfl
      · exact run_of_le_one h0 k _
      · rfl
    rw [this]
    ext i <;> simp
  obtain ⟨hn, hk⟩ := not_or.1 h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨d, hd⟩ : ∃ d, cats.size = d + 1 := ⟨cats.size - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  set v := cats.map Color.toZMod with hv
  let s : Fin (d + 1) → ZMod 3 := fun i => v.getD i 0
  -- the sequence of talks obeys the recurrence
  have hrec : ∀ j, out mixZ s (d + j + 1) =
      -(out mixZ s (d - 1 + j + 1) + out mixZ s (j + 1)) := by
    intro j
    rw [out_succ hd1, ite_eq_right (by omega), mixZ]
    congr 3 <;> omega
  -- every entry of the window is computed correctly
  have hb : ∀ j < d, ((cyclicConv MOD (2 ^ Nat.clog 2 (2 * d - 1))
      (padRev d (powX d (k * (d + 1)))) (padTalks d (firstTalks d v (2 * d))) (d - 1 + j) % 3
        : ℕ) : ZMod 3) = out mixZ s ((d + 1) * k + (j + 1)) := by
    intro j hj
    rw [cyclicConv_eq (Nat.le_pow_clog (by omega) _) (by omega) _ _ _ hj,
      show (d + 1) * k + (j + 1) = k * (d + 1) + j + 1 by ring,
      jump hd1 (a := fun j => out mixZ s (j + 1)) hrec]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [getD_firstTalks hd1 _ _ _ (by omega)]
  -- and the window is the state
  apply Array.ext
  · simp
  intro i hi _
  simp only [Array.size_ofFn] at hi
  simp only [Array.getElem_ofFn]
  apply Color.toZMod_injective
  rw [toZMod_run]
  have hstate : ∀ (n : ℕ) (hn : cats.size = n) (i : ℕ) (hi : i < n) (hi' : i < cats.size),
      (step mixZ)^[k + 1] (Color.toZMod ∘ fun i : Fin cats.size => cats[i]) ⟨i, hi'⟩ =
      (step mixZ)^[k + 1] (fun i : Fin n => v.getD i 0) ⟨i, hi⟩ := by
    rintro n rfl i hi hi'
    have : (Color.toZMod ∘ fun i : Fin cats.size => cats[i]) =
        fun i : Fin cats.size => v.getD i 0 := by
      funext i
      simp [hv]
    rw [this]
  rw [hstate (d + 1) hd i (by omega) hi]
  have hcat : (⟨i, by omega⟩ : Fin (d + 1)) = cat d i := by
    ext; simp [cat, Nat.mod_eq_of_lt (show i < d + 1 by omega)]
  rw [hcat]
  simp only [hd, Nat.add_sub_cancel, Nat.succ_eq_add_one]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [iterate_step_zero, ite_eq_left rfl, dite_eq_left (by omega)]
    simp only [Option.getD_some, Color.toZMod_ofZMod]
    rw [hb _ (by omega), Nat.sub_add_cancel hd1]
  · rw [iterate_step_cat k i hipos (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
    simp only [Option.getD_some, Color.toZMod_ofZMod]
    rw [hb _ (by omega), Nat.sub_add_cancel hipos]

/-- `solve` answers every input the problem allows. -/
theorem solve_correct (k : ℕ) (cats : Array Color) (h : cats.size ≤ 10 ^ 6) :
    solve k cats = Array.ofFn (run k fun i : Fin cats.size => cats[i]) :=
  solve_eq_run k cats (by unfold MOD; omega)

/-! `solve` also runs. These are the two examples from the problem statement. -/

#guard solve 1 #[.G, .R, .R] = #[.R, .G, .R]
#guard solve 4 #[.W, .R, .W, .R, .W] = #[.G, .G, .G, .W, .G]

end Cats
