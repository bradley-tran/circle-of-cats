import Cats.Talks
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

/-!
# The polynomial ring solution

In `𝔽₃[z] / (z^d + z + 1)`, `d = n - 1`, a state is encoded as
`-w₀ + w₁ z + … + w_(d-1) z^(d-1)`. The article checks numerically, for `n ≤ 59`, that running a
step backwards is multiplication by `t = -z - z²`. Here it is proved for all `n ≥ 2`
(`encode_step`), together with the consequences the solution relies on: `t` is a unit, `k` steps
are one power of its inverse (`encode_iterate`), and the encoding can be undone
(`encode_injective`).
-/

namespace Cats

open Polynomial Finset

section Encode

variable {A : Type*} [CommRing A] [Algebra (ZMod 3) A] {e : ℕ}

/-- The encoding of the state `w` of `n = e + 2` cats, evaluated at `z`. -/
def encode (z : A) (w : Fin (e + 2) → ZMod 3) : A :=
  -algebraMap (ZMod 3) A (w 0) +
    ∑ i ∈ range e, algebraMap (ZMod 3) A (w (cat (e + 1) (i + 1))) * z ^ (i + 1)

/-- The encoding of the window `σ (q + 1), …, σ (q + d)` of a sequence. -/
def window (z : A) (σ : ℕ → ZMod 3) (q : ℕ) : A :=
  -algebraMap (ZMod 3) A (σ (q + e + 1)) +
    ∑ i ∈ range e, algebraMap (ZMod 3) A (σ (q + i + 1)) * z ^ (i + 1)

/-- One *talk* backwards is multiplication by `z`. -/
theorem window_talk {z : A} (hz : z ^ (e + 1) + z + 1 = 0) {σ : ℕ → ZMod 3} {q : ℕ}
    (hσ : σ (q + e + 2) = -(σ (q + e + 1) + σ (q + 1))) :
    window (e := e) z σ q = z * window (e := e) z σ (q + 1) := by
  let g : ℕ → A := fun i => algebraMap (ZMod 3) A (σ (q + i + 1)) * z ^ (i + 1)
  have h1 : z * ∑ i ∈ range e, algebraMap (ZMod 3) A (σ (q + 1 + i + 1)) * z ^ (i + 1) =
      ∑ i ∈ range e, g (i + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [g, show q + 1 + i + 1 = q + (i + 1) + 1 by omega]
    ring
  have h2 : ∑ i ∈ range e, g (i + 1) + g 0 = ∑ i ∈ range e, g i + g e := by
    rw [← sum_range_succ', sum_range_succ]
  have hσ' := congrArg (algebraMap (ZMod 3) A) hσ
  rw [map_neg, map_add] at hσ'
  simp only [window, mul_add, h1, show q + 1 + e + 1 = q + e + 2 by omega]
  simp only [g, Nat.add_zero, Nat.zero_add, pow_one] at h2
  linear_combination -h2 + z * hσ' - algebraMap (ZMod 3) A (σ (q + e + 1)) * hz

theorem encode_iterate_eq_window (z : A) (s : Fin (e + 2) → ZMod 3) (k : ℕ) :
    encode z ((step mixZ)^[k + 1] s) = window (e := e) z (out mixZ s) ((e + 2) * k) := by
  have h0 := iterate_step_zero (mix := mixZ) (s := s) k
  have hc : cat (e + 1) 0 = 0 := rfl
  rw [hc] at h0
  rw [encode, window, h0]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [iterate_step_cat k (i + 1) (by omega) (by omega)]
  rfl

/-- **A step backwards is multiplication by `-z - z²`**, for every state that has already taken
one step. -/
theorem encode_step {z : A} (hz : z ^ (e + 1) + z + 1 = 0) (s : Fin (e + 2) → ZMod 3) (k : ℕ) :
    encode z ((step mixZ)^[k + 1] s) = (-z - z ^ 2) * encode z ((step mixZ)^[k + 2] s) := by
  have hσ : ∀ q, out mixZ s (q + e + 2) =
      -(out mixZ s (q + e + 1) + out mixZ s (q + 1)) := by
    intro q
    rw [out_succ (by omega), ite_eq_right (by omega), mixZ]
    congr 3
    omega
  have key : ∀ m q, window (e := e) z (out mixZ s) q =
      z ^ m * window (e := e) z (out mixZ s) (q + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro q
      rw [ih, window_talk hz (hσ _), pow_succ, mul_assoc, Nat.add_assoc]
  rw [encode_iterate_eq_window, encode_iterate_eq_window, key (e + 2), Nat.mul_succ]
  congr 1
  linear_combination z * hz

omit [Algebra (ZMod 3) A] in
/-- `t = -z - z²` is a unit: it is `z ^ n`, and `z` has the inverse `-(1 + z^(d-1))`. -/
theorem step_unit {z : A} (hz : z ^ (e + 1) + z + 1 = 0) :
    (-z - z ^ 2) * (-(1 + z ^ e)) ^ (e + 2) = 1 := by
  have h1 : -z - z ^ 2 = z ^ (e + 2) := by linear_combination -z * hz
  have h2 : z * -(1 + z ^ e) = 1 := by linear_combination -hz
  rw [h1, ← mul_pow, h2, one_pow]

/-- `k` more steps are one multiplication by the `k`-th power of the inverse of `t`. -/
theorem encode_iterate {z u : A} (hz : z ^ (e + 1) + z + 1 = 0) (hu : (-z - z ^ 2) * u = 1)
    (s : Fin (e + 2) → ZMod 3) (k : ℕ) :
    encode z ((step mixZ)^[k + 1] s) = u ^ k * encode z (step mixZ s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := encode_step hz s k
    linear_combination u * ih - u * h - encode z ((step mixZ)^[k + 2] s) * hu

end Encode

/-! ### Decoding -/

/-- The modulus `z^d + z + 1`. -/
noncomputable def modulus (e : ℕ) : (ZMod 3)[X] := X ^ (e + 1) + X + 1

theorem root_modulus (e : ℕ) :
    AdjoinRoot.root (modulus e) ^ (e + 1) + AdjoinRoot.root (modulus e) + 1 = 0 := by
  have h : AdjoinRoot.mk (modulus e) (X ^ (e + 1) + X + 1) = 0 := AdjoinRoot.mk_self
  rwa [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h

/-- With at least three cats, a state in which cat 0 and cat `n - 1` agree, as they do after every
step, can be read off its encoding. -/
theorem encode_injective {e : ℕ} (he : 1 ≤ e) {w w' : Fin (e + 2) → ZMod 3}
    (hw : w 0 = w (Fin.last _)) (hw' : w' 0 = w' (Fin.last _))
    (h : encode (AdjoinRoot.root (modulus e)) w = encode (AdjoinRoot.root (modulus e)) w') :
    w = w' := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p (w : Fin (e + 2) → ZMod 3) : (ZMod 3)[X] :=
    -C (w 0) + ∑ i ∈ range e, C (w (cat (e + 1) (i + 1))) * X ^ (i + 1)
  have hp : ∀ w, AdjoinRoot.mk (modulus e) (p w) = encode (AdjoinRoot.root (modulus e)) w := by
    intro w
    simp [p, encode, AdjoinRoot.algebraMap_eq]
  have hdeg : ∀ w, (p w).natDegree ≤ e := by
    intro w
    refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (mem_range.1 hi)
  have hm : (modulus e).natDegree = e + 1 := by
    have : (X + 1 : (ZMod 3)[X]).natDegree < e + 1 := by
      rw [show (X + 1 : (ZMod 3)[X]) = X + C 1 by simp, natDegree_X_add_C]; omega
    rw [modulus, add_assoc, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]),
      natDegree_X_pow]
  have hpp : p w - p w' = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_mk.1 ((hp w).trans (h.trans (hp w').symm))) ?_
    have := (natDegree_sub_le (p w) (p w')).trans (max_le (hdeg w) (hdeg w'))
    omega
  have hpp := sub_eq_zero.1 hpp
  have hc0 : ∀ w, (p w).coeff 0 = -w 0 := by
    intro w
    simp [p, coeff_X_pow]
  have hc : ∀ w, ∀ i < e, (p w).coeff (i + 1) = w (cat (e + 1) (i + 1)) := by
    intro w i hi
    simp [p, coeff_X_pow, hi]
  have h0 : w 0 = w' 0 := by
    have := congrArg (fun q => q.coeff 0) hpp
    simpa [hc0] using this
  funext j
  obtain ⟨j, hj⟩ := j
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact h0
  rcases Nat.lt_or_ge j (e + 1) with hlt | hge
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hij : (⟨i + 1, hj⟩ : Fin (e + 2)) = cat (e + 1) (i + 1) := by
      ext; simp [cat, Nat.mod_eq_of_lt (show i + 1 < e + 1 + 1 by omega)]
    have := congrArg (fun q => q.coeff (i + 1)) hpp
    simp only [hc _ i (by omega)] at this
    rw [hij, this]
  · have hlast : (⟨j, hj⟩ : Fin (e + 2)) = Fin.last _ := by ext; simp; omega
    rw [hlast, ← hw, ← hw', h0]

/-- **Correctness of the polynomial ring solution**: any state that agrees at its two ends and
encodes to `t^(-k) · encode (step s)` *is* the state after `k + 1` steps. -/
theorem ring_solution {e : ℕ} (he : 1 ≤ e) {u : AdjoinRoot (modulus e)}
    (hu : (-AdjoinRoot.root (modulus e) - AdjoinRoot.root (modulus e) ^ 2) * u = 1)
    (s w : Fin (e + 2) → ZMod 3) (k : ℕ) (hw : w 0 = w (Fin.last _))
    (h : encode (AdjoinRoot.root (modulus e)) w =
      u ^ k * encode (AdjoinRoot.root (modulus e)) (step mixZ s)) :
    w = (step mixZ)^[k + 1] s := by
  refine encode_injective he hw ?_ (h.trans (encode_iterate (root_modulus e) hu s k).symm)
  have h0 := iterate_step_zero (mix := mixZ) (s := s) k
  have h1 := iterate_step_cat (mix := mixZ) (s := s) k (e + 1) (by omega) le_rfl
  have hl : cat (e + 1) (e + 1) = Fin.last _ := by ext; simp [cat]
  rw [hl] at h1
  exact h0.trans h1.symm

end Cats
