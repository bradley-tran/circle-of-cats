module

public import Cats.Model
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Talk-by-Talk Linear Recurrence and Correlation ("Pure" Solution)

This file formalizes the mathematics behind `solution-pure.cpp`:
* Counting talks consecutively (`p = t * n + i`), from `p ≥ n - 1` onwards every talk satisfies
  the order-`d` (`d = n - 1`) linear recurrence over `ZMod 3`:
  `s_p = -(s_{p-1} + s_{p-d})`.
* Setting `a_j = s_{j+1}` and `P(x) = x^d + x^{d-1} + 1`, the shift operator satisfies
  `P(S) a = 0`, hence for `r = x^N mod P`:
  `a_{N+j} = ∑_{i < d} r_i * a_{i+j}`.
* This sum is the middle coefficient `d - 1 + j` of the polynomial product `(rev r) * A`,
  and remains unaffected by cyclic wrap-around modulo `X^L - 1` whenever `L ≥ 2d - 1`.
* In characteristic 3, `f ^ 3 = expand 3 f`, so computing `X^N mod P` via base-3 Horner
  recursion requires no polynomial multiplications at all.
-/

@[expose] public section

namespace Cats

open Polynomial Finset

/-! ### Multi-step talk invariant and linear recurrence -/

private lemma mod_ne_add_mod {a r n : ℕ} (hr1 : 0 < r) (hr2 : r < n) :
    a % n ≠ (a + r) % n := by
  intro h
  have hlt : a % n < n := Nat.mod_lt a (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hr2] at h
  by_cases hsum : a % n + r < n
  · rw [Nat.mod_eq_of_lt hsum] at h
    omega
  · have hsub : (a % n + r) % n = a % n + r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h
    omega

/-- After `p + 1` talks (`p ≥ n - 1`, `n ≥ 2`), cat `(p + 1) % n` holds `s_p`, and for every
`j < n - 1`, cat `(p - j) % n` holds `s_{p - j}`. -/
lemma runTalks_post_first_step {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) :
    ∀ p : ℕ, n - 1 ≤ p →
      runTalks (by omega) (p + 1) v ⟨(p + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        talkVal (by omega) v p ∧
      ∀ j : ℕ, j < n - 1 →
        runTalks (by omega) (p + 1) v ⟨(p - j) % n, Nat.mod_lt _ (by omega)⟩ =
          talkVal (by omega) v (p - j) := by
  intro p hp
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hbase : p + 1 = n - 1
    · have hne : p + 1 + 1 = n := by omega
      have hstep : runTalks (by omega) (p + 1 + 1) v = runTalks (by omega) n v :=
        congrArg (fun m => runTalks (by omega) m v) hne
      refine ⟨?_, ?_⟩
      · have hmod : (p + 1 + 1) % n = 0 := by rw [hne, Nat.mod_self]
        have hsz := step_zero hn v
        unfold step at hsz
        rw [hstep]
        have hfin : (⟨(p + 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        rw [hfin, hsz, hbase]
      · intro j hj
        have hpos : 1 ≤ p + 1 - j := by omega
        have hlt : p + 1 - j < n := by omega
        have hmod : (p + 1 - j) % n = p + 1 - j := Nat.mod_eq_of_lt hlt
        have hsp := step_of_pos hn v (p + 1 - j) hpos hlt
        unfold step at hsp
        rw [hstep]
        convert hsp using 2
        exact Fin.ext hmod
    · obtain ⟨hright, hwin⟩ := ih (by omega)
      refine ⟨runTalks_succ_right (by omega) v (p + 1), ?_⟩
      intro j hj
      cases j with
      | zero =>
        simpa using runTalks_succ_left (by omega) v (p + 1)
      | succ j' =>
        have hsub : p + 1 - (j' + 1) = p - j' := by omega
        rw [hsub]
        have hne1 : (p - j') % n ≠ (p + 1) % n := by
          have hadd : p + 1 = (p - j') + (j' + 1) := by omega
          rw [hadd]
          exact mod_ne_add_mod (by omega) (by omega)
        have hne2 : (p - j') % n ≠ (p + 1 + 1) % n := by
          have hadd : p + 1 + 1 = (p - j') + (j' + 2) := by omega
          rw [hadd]
          exact mod_ne_add_mod (by omega) (by omega)
        rw [runTalks_succ_other (by omega) v (p + 1)
          ⟨(p - j') % n, Nat.mod_lt _ (by omega)⟩ hne1 hne2]
        exact hwin j' (by omega)

/-- From talk `p = n - 1` onwards, the talk sequence satisfies the linear recurrence
`s_p = -(s_{p-1} + s_{p-(n-1)})`. -/
theorem talkVal_recurrence {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3)
    (p : ℕ) (hp : n - 1 ≤ p) :
    talkVal (by omega) v p =
      -(talkVal (by omega) v (p - 1) + talkVal (by omega) v (p - (n - 1))) := by
  by_cases hbase : p = n - 1
  · subst hbase
    have h1 : n - 1 - 1 = n - 2 := by omega
    have h2 : n - 1 - (n - 1) = 0 := by omega
    rw [h1, h2]
    exact talkVal_last_first_step hn v
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    obtain ⟨hright, hwin⟩ := runTalks_post_first_step hn v q (by omega)
    rw [talkVal_eq_neg_sum]
    have h1 : runTalks (by omega) (q + 1) v ⟨(q + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        talkVal (by omega) v q := hright
    have hmod : (q + 1 + 1) % n = (q - (n - 2)) % n := by
      have hadd : q + 1 + 1 = (q - (n - 2)) + n := by omega
      rw [hadd, Nat.add_mod_right]
    have h2 : runTalks (by omega) (q + 1) v ⟨(q + 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        talkVal (by omega) v (q - (n - 2)) := by
      convert hwin (n - 2) (by omega) using 2
      exact Fin.ext hmod
    rw [h1, h2]
    have hsub1 : q + 1 - 1 = q := by omega
    have hsub2 : q + 1 - (n - 1) = q - (n - 2) := by omega
    rw [hsub1, hsub2]

/-- Shifted talk sequence `a_j = s_{j + 1}` used by `solution-pure.cpp`. -/
def talkSeq {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) (j : ℕ) : ZMod 3 :=
  talkVal hn v (j + 1)

/-- The shifted talk sequence satisfies `a_{j+d} + a_{j+d-1} + a_j = 0` for all `j`
(where `d = n - 1`). -/
theorem talkSeq_recurrence {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) (j : ℕ) :
    talkSeq (by omega) v (j + (n - 1)) +
      talkSeq (by omega) v (j + (n - 1) - 1) +
      talkSeq (by omega) v j = 0 := by
  have hrec := talkVal_recurrence hn v (j + (n - 1) + 1) (by omega)
  have h1 : j + (n - 1) + 1 - 1 = j + (n - 1) - 1 + 1 := by omega
  have h2 : j + (n - 1) + 1 - (n - 1) = j + 1 := by omega
  rw [h1, h2] at hrec
  unfold talkSeq
  rw [hrec]
  ring

/-- State after `k ≥ 1` full steps expressed as a contiguous window of `talkSeq` starting at
`N = (k - 1) * n`. -/
theorem step_iter_eq_talkSeq {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3)
    (k : ℕ) (hk : 1 ≤ k) :
    ((step (by omega))^[k] v) ⟨0, by omega⟩ =
      talkSeq (by omega) v ((k - 1) * n + (n - 1) - 1) ∧
    ∀ i : ℕ, 1 ≤ i → (hi : i < n) →
      ((step (by omega))^[k] v) ⟨i, hi⟩ =
        talkSeq (by omega) v ((k - 1) * n + i - 1) := by
  have hkn : k * n = (k * n - 1) + 1 := by
    have : 1 * 2 ≤ k * n := Nat.mul_le_mul hk hn
    omega
  have hp : n - 1 ≤ k * n - 1 := by
    have : 1 * n ≤ k * n := Nat.mul_le_mul_right n hk
    omega
  have hmul : k * n = (k - 1) * n + n := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.succ_mul]
  have hstep : (step (by omega))^[k] v = runTalks (by omega) ((k * n - 1) + 1) v := by
    rw [← runTalks_mul (by omega) k v]
    exact congrArg (fun m => runTalks (by omega) m v) hkn
  obtain ⟨hright, hwin⟩ := runTalks_post_first_step hn v (k * n - 1) hp
  refine ⟨?_, ?_⟩
  · rw [hstep]
    have hmod : (k * n - 1 + 1) % n = 0 := by
      rw [← hkn, Nat.mul_mod_left]
    have hval : runTalks (by omega) (k * n - 1 + 1) v ⟨0, by omega⟩ =
        talkVal (by omega) v (k * n - 1) := by
      convert hright using 2
      exact Fin.ext hmod.symm
    rw [hval]
    unfold talkSeq
    congr 1
    omega
  · intro i hi1 hi2
    rw [hstep]
    have hj : n - 1 - i < n - 1 := by omega
    have hsub : k * n - 1 - (n - 1 - i) = (k - 1) * n + i := by omega
    have hmod : ((k - 1) * n + i) % n = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi2]
    have hval := hwin (n - 1 - i) hj
    have hfin : (⟨i, hi2⟩ : Fin n) =
        ⟨(k * n - 1 - (n - 1 - i)) % n, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp
      rw [hsub, hmod]
    rw [hfin, hval, hsub]
    unfold talkSeq
    congr 1
    omega

/-! ### Characteristic trinomial, shift operator, and correlation -/

/-- Characteristic trinomial `P_d(x) = x^d + x^{d-1} + 1` of the talk recurrence. -/
noncomputable def talkPoly (d : ℕ) : Polynomial (ZMod 3) :=
  X ^ d + X ^ (d - 1) + 1

lemma talkPoly_eq_add (d : ℕ) :
    talkPoly d = X ^ d + (X ^ (d - 1) + 1) := by
  simp [talkPoly, add_assoc]

lemma degree_X_pow_sub_one_add_one_lt {d : ℕ} (hd : 1 ≤ d) :
    ((X ^ (d - 1) + 1 : Polynomial (ZMod 3))).degree < (X ^ d : Polynomial (ZMod 3)).degree := by
  rw [degree_X_pow]
  have h1 : (X ^ (d - 1) : Polynomial (ZMod 3)).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_X_pow]
  have h2 : (1 : Polynomial (ZMod 3)).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_one]
    exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
  have hlt : ((d - 1 : ℕ) : WithBot ℕ) < ((d : ℕ) : WithBot ℕ) :=
    WithBot.coe_lt_coe.mpr (show d - 1 < d by omega)
  exact (degree_add_le _ _).trans_lt ((max_le h1 h2).trans_lt hlt)

/-- `talkPoly d` is monic for every `d ≥ 1`. -/
theorem talkPoly_monic {d : ℕ} (hd : 1 ≤ d) : (talkPoly d).Monic := by
  rw [talkPoly_eq_add]
  exact (monic_X_pow d).add_of_left (degree_X_pow_sub_one_add_one_lt hd)

/-- `talkPoly d` has degree `d` for every `d ≥ 1`. -/
theorem talkPoly_natDegree {d : ℕ} (hd : 1 ≤ d) : (talkPoly d).natDegree = d := by
  rw [talkPoly_eq_add]
  have hlt := degree_X_pow_sub_one_add_one_lt hd
  rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

/-- Left-shift linear endomorphism `(S a)_j = a_{j + 1}` on `ℕ → ZMod 3`. -/
def shiftLin : (ℕ → ZMod 3) →ₗ[ZMod 3] (ℕ → ZMod 3) where
  toFun a j := a (j + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shiftLin_pow_apply (m : ℕ) (a : ℕ → ZMod 3) (j : ℕ) :
    (shiftLin ^ m) a j = a (j + m) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shiftLin ^ m) a (j + 1) = a (j + (m + 1))
    rw [ih]
    congr 1
    omega

lemma aeval_shiftLin_apply (f : Polynomial (ZMod 3)) (a : ℕ → ZMod 3) (j : ℕ) :
    Polynomial.aeval shiftLin f a j =
      ∑ i ∈ range (f.natDegree + 1), f.coeff i * a (i + j) := by
  rw [aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply, shiftLin_pow_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm]

lemma aeval_shiftLin_eq_sum_range {f : Polynomial (ZMod 3)} {d : ℕ}
    (hf : f.natDegree < d ∨ f = 0) (a : ℕ → ZMod 3) (j : ℕ) :
    Polynomial.aeval shiftLin f a j = ∑ i ∈ range d, f.coeff i * a (i + j) := by
  rw [aeval_shiftLin_apply]
  rcases hf with hlt | rfl
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlt)) ?_
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
  · simp

/-- The characteristic trinomial `talkPoly (n - 1)` annihilates `talkSeq` via the shift operator. -/
theorem aeval_talkPoly_talkSeq {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) :
    Polynomial.aeval shiftLin (talkPoly (n - 1)) (talkSeq (by omega) v) = 0 := by
  funext j
  simp only [talkPoly, map_add, map_pow, map_one, aeval_X, LinearMap.add_apply,
    one_apply_eq_self, Pi.add_apply, Pi.zero_apply, shiftLin_pow_apply]
  have h1 : j + (n - 1) - 1 = j + (n - 1 - 1) := by omega
  have hrec := talkSeq_recurrence hn v j
  rw [h1] at hrec
  exact hrec

/-- Remainder representation: for `r = X^N %ₘ talkPoly d`, every term `a_{N+j}` is the
dot product of `r` with `a_j, …, a_{j+d-1}`. -/
theorem talkSeq_eq_sum_modByMonic {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3)
    (N j : ℕ) :
    talkSeq (by omega) v (N + j) =
      ∑ i ∈ range (n - 1),
        ((X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly (n - 1)).coeff i *
          talkSeq (by omega) v (i + j) := by
  set d := n - 1
  have hd : 1 ≤ d := by omega
  have hmonic : (talkPoly d).Monic := talkPoly_monic hd
  set q := (X ^ N : Polynomial (ZMod 3)) /ₘ talkPoly d
  set r := (X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly d
  have hdiv : r + talkPoly d * q = X ^ N :=
    modByMonic_add_div (X ^ N : Polynomial (ZMod 3)) (talkPoly d)
  have haeval : Polynomial.aeval shiftLin (X ^ N : Polynomial (ZMod 3)) (talkSeq (by omega) v) =
      Polynomial.aeval shiftLin r (talkSeq (by omega) v) := by
    rw [← hdiv, map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp]
    have hcomm : Polynomial.aeval shiftLin (talkPoly d)
        (Polynomial.aeval shiftLin q (talkSeq (by omega) v)) =
        Polynomial.aeval shiftLin q (Polynomial.aeval shiftLin (talkPoly d)
          (talkSeq (by omega) v)) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
    rw [hcomm, aeval_talkPoly_talkSeq hn v, map_zero, add_zero]
  have hlhs : Polynomial.aeval shiftLin (X ^ N : Polynomial (ZMod 3)) (talkSeq (by omega) v) j =
      talkSeq (by omega) v (N + j) := by
    simp [shiftLin_pow_apply, Nat.add_comm]
  rw [← hlhs, haeval]
  apply aeval_shiftLin_eq_sum_range
  by_cases hr0 : r = 0
  · exact Or.inr hr0
  · left
    have hdeg := natDegree_modByMonic_lt (X ^ N : Polynomial (ZMod 3)) hmonic
      (by
        intro h1
        have hnd : (talkPoly d).natDegree = 0 := by rw [h1, natDegree_one]
        rw [talkPoly_natDegree hd] at hnd
        omega)
    rwa [talkPoly_natDegree hd] at hdeg

/-- Reverse the low `d` coefficients of a polynomial: `(revPoly d r).coeff i = r.coeff (d - 1 - i)`
for `i < d`. -/
noncomputable def revPoly (d : ℕ) (r : Polynomial (ZMod 3)) : Polynomial (ZMod 3) :=
  ∑ i ∈ range d, C (r.coeff (d - 1 - i)) * X ^ i

lemma coeff_revPoly (d : ℕ) (r : Polynomial (ZMod 3)) (i : ℕ) :
    (revPoly d r).coeff i = if i < d then r.coeff (d - 1 - i) else 0 := by
  simp only [revPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range d) i]
  simp [Finset.mem_range]

lemma natDegree_revPoly_lt {d : ℕ} (hd : 1 ≤ d) (r : Polynomial (ZMod 3)) :
    (revPoly d r).natDegree < d := by
  by_cases h0 : revPoly d r = 0
  · simp [h0]; omega
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_revPoly]
    simp [show ¬ k < d by omega]

/-- Generating polynomial of the first `m` terms of a sequence `a`. -/
noncomputable def seqWindow (a : ℕ → ZMod 3) (m : ℕ) : Polynomial (ZMod 3) :=
  ∑ i ∈ range m, C (a i) * X ^ i

lemma coeff_seqWindow (a : ℕ → ZMod 3) (m i : ℕ) :
    (seqWindow a m).coeff i = if i < m then a i else 0 := by
  simp only [seqWindow, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range m) i]
  simp [Finset.mem_range]

lemma natDegree_seqWindow_lt {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ZMod 3) :
    (seqWindow a m).natDegree < m := by
  by_cases h0 : seqWindow a m = 0
  · simp [h0]; omega
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_seqWindow]
    simp [show ¬ k < m by omega]

/-- Correlation / middle-product theorem: for `j < d`, coefficient `d - 1 + j` of
`revPoly d r * seqWindow a (2 * d - 1)` is `a_{N + j}`. -/
theorem talkSeq_eq_mul_coeff {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3)
    (N j : ℕ) (hj : j < n - 1) :
    (revPoly (n - 1) ((X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly (n - 1)) *
      seqWindow (talkSeq (by omega) v) (2 * (n - 1) - 1)).coeff (n - 1 - 1 + j) =
      talkSeq (by omega) v (N + j) := by
  set d := n - 1
  set r := (X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly d
  rw [talkSeq_eq_sum_modByMonic hn v N j, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
    (revPoly d r).coeff x * (seqWindow (talkSeq (by omega) v) (2 * d - 1)).coeff y)]
  have hsub : ∑ k ∈ range (d - 1 + j + 1),
      (revPoly d r).coeff k *
        (seqWindow (talkSeq (by omega) v) (2 * d - 1)).coeff (d - 1 + j - k) =
      ∑ k ∈ range d, r.coeff (d - 1 - k) * talkSeq (by omega) v (d - 1 - k + j) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d ≤ d - 1 + j + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [coeff_revPoly, coeff_seqWindow]
      simp only [hk, show d - 1 + j - k < 2 * d - 1 by omega, ↓reduceIte]
      congr 2
      omega
    · intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      rw [coeff_revPoly]
      simp [show ¬ k < d by omega]
  rw [hsub]
  refine Finset.sum_bij (fun k _ => d - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h
    rw [Finset.mem_range] at hk1 hk2; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨d - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

/-- Cyclic convolution safety: reducing `revPoly d r * seqWindow a (2 * d - 1)` modulo
`X^L - 1` (as done by an NTT of length `L ≥ 2 * d - 1`) preserves all `d` middle coefficients
at indices `d - 1 + j` (`j < d`). -/
theorem talkSeq_eq_cyclic_mul_coeff {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3)
    (N L j : ℕ) (hL : 2 * (n - 1) - 1 ≤ L) (hj : j < n - 1) :
    ((revPoly (n - 1) ((X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly (n - 1)) *
      seqWindow (talkSeq (by omega) v) (2 * (n - 1) - 1)) %ₘ
        (X ^ L - 1 : Polynomial (ZMod 3))).coeff (n - 1 - 1 + j) =
      talkSeq (by omega) v (N + j) := by
  set d := n - 1
  have hd : 1 ≤ d := by omega
  have hLpos : 1 ≤ L := by omega
  set f := revPoly d ((X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly d) *
    seqWindow (talkSeq (by omega) v) (2 * d - 1)
  have hmonic : (X ^ L - 1 : Polynomial (ZMod 3)).Monic := by
    rw [sub_eq_add_neg]
    refine (monic_X_pow L).add_of_left ?_
    rw [degree_neg, degree_one, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hLpos
  have hdiv : f %ₘ (X ^ L - 1) + (X ^ L - 1) * (f /ₘ (X ^ L - 1)) = f :=
    modByMonic_add_div f (X ^ L - 1)
  have hf_deg : f.natDegree ≤ 3 * d - 3 := by
    have h1 := natDegree_revPoly_lt hd ((X ^ N : Polynomial (ZMod 3)) %ₘ talkPoly d)
    have h2 := natDegree_seqWindow_lt (by omega : 1 ≤ 2 * d - 1) (talkSeq (by omega) v)
    calc
      f.natDegree ≤ (revPoly d _).natDegree + (seqWindow _ (2 * d - 1)).natDegree :=
        natDegree_mul_le
      _ ≤ (d - 1) + (2 * d - 2) := by omega
      _ = 3 * d - 3 := by omega
  have hndL : (X ^ L - 1 : Polynomial (ZMod 3)).natDegree = L := by
    rw [sub_eq_add_neg]
    have hlt : (-1 : Polynomial (ZMod 3)).degree < (X ^ L : Polynomial (ZMod 3)).degree := by
      rw [degree_neg, degree_one, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hLpos
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hq_deg : (f /ₘ (X ^ L - 1)).natDegree < d - 1 ∨ f /ₘ (X ^ L - 1) = 0 := by
    by_cases hq0 : f /ₘ (X ^ L - 1) = 0
    · exact Or.inr hq0
    · left
      have hle : L ≤ f.natDegree := by
        by_contra hnot
        have hlt : f.natDegree < L := Nat.lt_of_not_le hnot
        have hlt_deg : f.degree < (X ^ L - 1 : Polynomial (ZMod 3)).degree := by
          by_cases hf0 : f = 0
          · rw [hf0, degree_zero, degree_eq_natDegree hmonic.ne_zero, hndL]
            exact WithBot.bot_lt_coe L
          · rw [degree_eq_natDegree hf0, degree_eq_natDegree hmonic.ne_zero, hndL]
            exact WithBot.coe_lt_coe.mpr hlt
        exact hq0 ((divByMonic_eq_zero_iff hmonic).mpr hlt_deg)
      have hdiv_deg : (f /ₘ (X ^ L - 1)).natDegree = f.natDegree - L := by
        rw [natDegree_divByMonic f hmonic, hndL]
      omega
  have hzero : ((X ^ L - 1 : Polynomial (ZMod 3)) * (f /ₘ (X ^ L - 1))).coeff (d - 1 + j) = 0 := by
    rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
    simp only [show ¬ L ≤ d - 1 + j by omega, ↓reduceIte, zero_sub, neg_eq_zero]
    rcases hq_deg with hlt | hq0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · simp [hq0]
  have hcoeff := congrArg (fun p : Polynomial (ZMod 3) => p.coeff (d - 1 + j)) hdiv
  simp only [coeff_add, hzero, add_zero] at hcoeff
  rw [hcoeff]
  exact talkSeq_eq_mul_coeff hn v N j hj

/-- End-to-end correctness of the pure recurrence & correlation algorithm (`solution-pure.cpp`):
after `k ≥ 1` steps, cat `i` (`1 ≤ i < n`) has color given by coefficient `d - 1 + (i - 1)` of
`revPoly d (X^((k-1)*n) %ₘ talkPoly d) * seqWindow a (2*d - 1)`, and cat `0` matches cat `n - 1`. -/
theorem pure_solution_correct {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3)
    (k : ℕ) (hk : 1 ≤ k) :
    let d := n - 1
    let prod := revPoly d ((X ^ ((k - 1) * n) : Polynomial (ZMod 3)) %ₘ talkPoly d) *
      seqWindow (talkSeq (by omega) v) (2 * d - 1)
    ((step (by omega))^[k] v) ⟨0, by omega⟩ = prod.coeff (2 * d - 2) ∧
    ∀ i : ℕ, 1 ≤ i → (hi : i < n) →
      ((step (by omega))^[k] v) ⟨i, hi⟩ = prod.coeff (d - 1 + (i - 1)) := by
  intro d prod
  obtain ⟨h0, hpos⟩ := step_iter_eq_talkSeq hn v k hk
  refine ⟨?_, ?_⟩
  · rw [h0]
    have h := talkSeq_eq_mul_coeff hn v ((k - 1) * n) (d - 1) (by omega)
    have hidx1 : n - 1 - 1 + (d - 1) = 2 * d - 2 := by omega
    have hidx2 : (k - 1) * n + (d - 1) = (k - 1) * n + (n - 1) - 1 := by omega
    rw [hidx1, hidx2] at h
    exact h.symm
  · intro i hi1 hi2
    rw [hpos i hi1 hi2]
    have h := talkSeq_eq_mul_coeff hn v ((k - 1) * n) (i - 1) (by omega)
    have hidx2 : (k - 1) * n + (i - 1) = (k - 1) * n + i - 1 := by omega
    rw [hidx2] at h
    exact h.symm

/-! ### Characteristic-3 Frobenius map and multiplication-free base-3 Horner powering -/

/-- Frobenius identity in `(ZMod 3)[X]`: cubing a polynomial expands its exponents by 3. -/
theorem poly_pow_three_eq_expand (f : Polynomial (ZMod 3)) :
    f ^ 3 = Polynomial.expand (ZMod 3) 3 f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_pow_char, map_add, hp, hq]
  | monomial n a =>
    have ha3 : a ^ 3 = a := by fin_cases a <;> rfl
    rw [← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, ha3, map_mul, expand_C,
      map_pow, expand_X, ← pow_mul, ← pow_mul, mul_comm n 3]

/-- Coefficient formula for cubing in `(ZMod 3)[X]`: coefficient `j` moves to `3j`. -/
theorem coeff_pow_three (f : Polynomial (ZMod 3)) (m : ℕ) :
    (f ^ 3).coeff m = if 3 ∣ m then f.coeff (m / 3) else 0 := by
  rw [poly_pow_three_eq_expand, coeff_expand (by decide : 0 < 3)]

/-- Multiplication-free base-3 Horner exponentiation modulo `P`:
each ternary digit performs a Frobenius expansion `f(X) ↦ f(X^3) * X^digit` followed by
remainder modulo `P`. -/
noncomputable def hornerModPow3 (P : Polynomial (ZMod 3)) (N : ℕ) : Polynomial (ZMod 3) :=
  if N = 0 then (1 : Polynomial (ZMod 3)) %ₘ P
  else (Polynomial.expand (ZMod 3) 3 (hornerModPow3 P (N / 3)) * X ^ (N % 3)) %ₘ P
termination_by N
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹N ≠ 0›) (by decide)

private lemma modByMonic_mul_modByMonic_left {P : Polynomial (ZMod 3)} (hP : P.Monic)
    (a b : Polynomial (ZMod 3)) :
    ((a %ₘ P) * b) %ₘ P = (a * b) %ₘ P := by
  have hdiv : a %ₘ P + P * (a /ₘ P) = a := modByMonic_add_div a P
  have hsub : (a %ₘ P) * b - a * b = P * (-(a /ₘ P) * b) := by
    calc
      (a %ₘ P) * b - a * b = (a %ₘ P) * b - (a %ₘ P + P * (a /ₘ P)) * b := by
        nth_rw 2 [← hdiv]
      _ = P * (-(a /ₘ P) * b) := by ring
  have hdvd : P ∣ (a %ₘ P) * b - a * b := ⟨-(a /ₘ P) * b, hsub⟩
  have hzero : ((a %ₘ P) * b - a * b) %ₘ P = 0 :=
    (modByMonic_eq_zero_iff_dvd hP).mpr hdvd
  rw [sub_modByMonic] at hzero
  exact sub_eq_zero.mp hzero

private lemma modByMonic_pow {P : Polynomial (ZMod 3)} (hP : P.Monic)
    (a : Polynomial (ZMod 3)) (m : ℕ) :
    ((a %ₘ P) ^ m) %ₘ P = (a ^ m) %ₘ P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc
      ((a %ₘ P) ^ m * (a %ₘ P)) %ₘ P
        = (((a %ₘ P) ^ m %ₘ P) * (a %ₘ P)) %ₘ P :=
          (modByMonic_mul_modByMonic_left hP _ _).symm
      _ = (((a ^ m) %ₘ P) * (a %ₘ P)) %ₘ P := by rw [ih]
      _ = ((a ^ m) * (a %ₘ P)) %ₘ P := modByMonic_mul_modByMonic_left hP _ _
      _ = ((a %ₘ P) * a ^ m) %ₘ P := by rw [mul_comm]
      _ = (a * a ^ m) %ₘ P := modByMonic_mul_modByMonic_left hP _ _
      _ = (a ^ m * a) %ₘ P := by rw [mul_comm]

/-- Correctness of `hornerModPow3`: for every monic `P` and every `N : ℕ`,
`hornerModPow3 P N = X^N %ₘ P`. -/
theorem hornerModPow3_eq {P : Polynomial (ZMod 3)} (hP : P.Monic) (N : ℕ) :
    hornerModPow3 P N = (X ^ N : Polynomial (ZMod 3)) %ₘ P := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rw [hornerModPow3]
    split_ifs with h0
    · subst h0; simp
    · have hlt : N / 3 < N := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (N / 3) hlt, ← poly_pow_three_eq_expand]
      calc
        (((X ^ (N / 3) : Polynomial (ZMod 3)) %ₘ P) ^ 3 * X ^ (N % 3)) %ₘ P
          = ((((X ^ (N / 3) : Polynomial (ZMod 3)) %ₘ P) ^ 3 %ₘ P) * X ^ (N % 3)) %ₘ P :=
            (modByMonic_mul_modByMonic_left hP _ _).symm
        _ = ((((X ^ (N / 3) : Polynomial (ZMod 3)) ^ 3) %ₘ P) * X ^ (N % 3)) %ₘ P := by
            rw [modByMonic_pow hP]
        _ = (((X ^ (N / 3) : Polynomial (ZMod 3)) ^ 3) * X ^ (N % 3)) %ₘ P :=
            modByMonic_mul_modByMonic_left hP _ _
        _ = (X ^ N : Polynomial (ZMod 3)) %ₘ P := by
            rw [← pow_mul, ← pow_add, mul_comm (N / 3) 3, Nat.div_add_mod]

end Cats
