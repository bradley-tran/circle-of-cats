module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Circle of Cats: Problem Model and $\mathbb{F}_3$ Linearity

This file formalizes the "Circle of Cats" problem:
* $n$ cats in a circle each hold a color in `{W, R, G}`.
* When two cats of different colors talk, both change to the third color; if they have
  the same color, nothing changes.
* Under the bijection `W ↦ 0, R ↦ 1, G ↦ 2` into `ZMod 3`, talking sends `(a, b)` to
  `-(a + b)`, making each talk and each full step a linear map over `ZMod 3`.

We also establish:
* `runTalks_mul`: running `k * n` consecutive talks equals iterating one full step `k` times.
* The exact single-step equations (`talkVal_zero`, `talkVal_first_step`,
  `talkVal_last_first_step`, `step_zero`, `step_of_pos`, `step_zero_eq_last`).
* Stabilization after one step for `n ≤ 3` (`step_step_eq_step_of_le_three`).
-/

@[expose] public section

namespace Cats

open Matrix

/-- The three colors a cat can have: white, red, or green. -/
inductive Color : Type
  | W
  | R
  | G
  deriving DecidableEq, Repr

namespace Color

/-- Two cats of different colors both become the third color; same colors stay unchanged. -/
def talk : Color → Color → Color
  | W, W => W
  | R, R => R
  | G, G => G
  | W, R => G
  | R, W => G
  | W, G => R
  | G, W => R
  | R, G => W
  | G, R => W

/-- Encoding of colors into `ZMod 3`: `W ↦ 0`, `R ↦ 1`, `G ↦ 2`. -/
def toZMod : Color → ZMod 3
  | W => 0
  | R => 1
  | G => 2

/-- Decoding from `ZMod 3` back to `Color`. -/
def ofZMod : ZMod 3 → Color
  | 0 => W
  | 1 => R
  | 2 => G

@[simp]
lemma ofZMod_toZMod (c : Color) : ofZMod c.toZMod = c := by
  cases c <;> rfl

@[simp]
lemma toZMod_ofZMod (x : ZMod 3) : (ofZMod x).toZMod = x := by
  fin_cases x <;> rfl

/-- The bijection `Color ≃ ZMod 3`. -/
def equivZMod : Color ≃ ZMod 3 where
  toFun := toZMod
  invFun := ofZMod
  left_inv := ofZMod_toZMod
  right_inv := toZMod_ofZMod

/-- Over `ZMod 3`, talking is the linear operation `(a, b) ↦ -(a + b)`. -/
lemma toZMod_talk (a b : Color) : (a.talk b).toZMod = -(a.toZMod + b.toZMod) := by
  cases a <;> cases b <;> decide

@[simp]
lemma talk_self (a : Color) : a.talk a = a := by
  cases a <;> rfl

lemma talk_comm (a b : Color) : a.talk b = b.talk a := by
  cases a <;> cases b <;> rfl

end Color

/-- Single talk between cat `i` and cat `j` in color coordinates. -/
def talkAtColor {n : ℕ} (i j : Fin n) (s : Fin n → Color) : Fin n → Color :=
  fun k => if k = i ∨ k = j then (s i).talk (s j) else s k

/-- Single talk between cat `i` and cat `j` in `ZMod 3` coordinates. -/
def talkAt {n : ℕ} (i j : Fin n) (v : Fin n → ZMod 3) : Fin n → ZMod 3 :=
  fun k => if k = i ∨ k = j then -(v i + v j) else v k

lemma talkAt_toZMod {n : ℕ} (i j : Fin n) (s : Fin n → Color) :
    (fun k => (talkAtColor i j s k).toZMod) = talkAt i j (fun k => (s k).toZMod) := by
  funext k
  simp only [talkAtColor, talkAt]
  split_ifs
  · exact Color.toZMod_talk (s i) (s j)
  · rfl

lemma talkAt_self {n : ℕ} (i : Fin n) (v : Fin n → ZMod 3) :
    talkAt i i v = v := by
  funext k
  simp only [talkAt, or_self]
  split_ifs with h
  · subst h
    have h3 : (2 : ZMod 3) + 1 = 0 := by decide
    linear_combination -v k * h3
  · rfl

/-- Single talk between cat `i` and cat `j` as a `ZMod 3`-linear endomorphism. -/
def talkAtLin {n : ℕ} (i j : Fin n) : (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3) where
  toFun := talkAt i j
  map_add' u v := by
    funext k
    simp only [talkAt, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    funext k
    simp only [talkAt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
lemma talkAtLin_apply {n : ℕ} (i j : Fin n) (v : Fin n → ZMod 3) :
    talkAtLin i j v = talkAt i j v := rfl

/-- Run `m` consecutive talks around the circle in color coordinates:
talk `p` is between cat `p % n` and cat `(p + 1) % n`. -/
def runTalksColor {n : ℕ} (hn : 0 < n) : ℕ → (Fin n → Color) → (Fin n → Color)
  | 0, s => s
  | m + 1, s =>
    let i : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
    let j : Fin n := ⟨(m + 1) % n, Nat.mod_lt (m + 1) hn⟩
    talkAtColor i j (runTalksColor hn m s)

/-- Run `m` consecutive talks around the circle in `ZMod 3` coordinates. -/
def runTalks {n : ℕ} (hn : 0 < n) : ℕ → (Fin n → ZMod 3) → (Fin n → ZMod 3)
  | 0, v => v
  | m + 1, v =>
    let i : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
    let j : Fin n := ⟨(m + 1) % n, Nat.mod_lt (m + 1) hn⟩
    talkAt i j (runTalks hn m v)

/-- `runTalks` packaged as a `ZMod 3`-linear endomorphism. -/
def runTalksLin {n : ℕ} (hn : 0 < n) : ℕ → (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3)
  | 0 => LinearMap.id
  | m + 1 =>
    let i : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
    let j : Fin n := ⟨(m + 1) % n, Nat.mod_lt (m + 1) hn⟩
    (talkAtLin i j).comp (runTalksLin hn m)

@[simp]
lemma runTalksLin_apply {n : ℕ} (hn : 0 < n) (m : ℕ) (v : Fin n → ZMod 3) :
    runTalksLin hn m v = runTalks hn m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [runTalksLin, runTalks, ih]

lemma runTalks_toZMod {n : ℕ} (hn : 0 < n) (m : ℕ) (s : Fin n → Color) :
    (fun k => (runTalksColor hn m s k).toZMod) = runTalks hn m (fun k => (s k).toZMod) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [runTalksColor, runTalks, talkAt_toZMod, ih]

/-- One full step of the circle: `n` sequential talks `(0,1), (1,2), …, (n-1, 0)`. -/
def stepColor {n : ℕ} (hn : 0 < n) (s : Fin n → Color) : Fin n → Color :=
  runTalksColor hn n s

/-- One full step in `ZMod 3` coordinates. -/
def step {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) : Fin n → ZMod 3 :=
  runTalks hn n v

/-- One full step as a `ZMod 3`-linear map `M`. -/
def stepLin {n : ℕ} (hn : 0 < n) : (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3) :=
  runTalksLin hn n

/-- The `n × n` step matrix `M` over `ZMod 3`. -/
noncomputable def stepMatrix {n : ℕ} (hn : 0 < n) : Matrix (Fin n) (Fin n) (ZMod 3) :=
  LinearMap.toMatrix' (stepLin hn)

@[simp]
lemma stepLin_apply {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) :
    stepLin hn v = step hn v :=
  runTalksLin_apply hn n v

lemma stepMatrix_mulVec {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) :
    stepMatrix hn *ᵥ v = step hn v := by
  simp [stepMatrix]

lemma step_toZMod {n : ℕ} (hn : 0 < n) (s : Fin n → Color) :
    (fun k => (stepColor hn s k).toZMod) = step hn (fun k => (s k).toZMod) :=
  runTalks_toZMod hn n s

lemma step_iterate_toZMod {n : ℕ} (hn : 0 < n) (k : ℕ) (s : Fin n → Color) :
    (fun i => ((stepColor hn)^[k] s i).toZMod) = (step hn)^[k] (fun i => (s i).toZMod) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_toZMod, ih]

lemma stepLin_pow_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (v : Fin n → ZMod 3) :
    (stepLin hn ^ k) v = (step hn)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, stepLin_apply, ih, Function.iterate_succ_apply']

lemma stepMatrix_pow_mulVec {n : ℕ} (hn : 0 < n) (k : ℕ) (v : Fin n → ZMod 3) :
    (stepMatrix hn ^ k) *ᵥ v = (step hn)^[k] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, stepMatrix_mulVec, Function.iterate_succ_apply']

/-- Splitting `runTalks` at any multiple of `n`. -/
lemma runTalks_add_of_dvd {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : n ∣ a) (b : ℕ)
    (v : Fin n → ZMod 3) :
    runTalks hn (a + b) v = runTalks hn b (runTalks hn a v) := by
  induction b with
  | zero => simp [runTalks]
  | succ b ih =>
    rcases ha with ⟨q, rfl⟩
    rw [← Nat.add_assoc, runTalks, runTalks, ih]
    have h1 : (n * q + b) % n = b % n := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    have h2 : (n * q + b + 1) % n = (b + 1) % n := by
      rw [Nat.add_assoc, Nat.add_comm (n * q), Nat.add_mul_mod_self_left]
    have hi : (⟨(n * q + b) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨b % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext h1
    have hj : (⟨(n * q + b + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(b + 1) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext h2
    simp only [hi, hj]

/-- Running `k * n` consecutive talks is the same as taking `k` full steps. -/
theorem runTalks_mul {n : ℕ} (hn : 0 < n) (k : ℕ) (v : Fin n → ZMod 3) :
    runTalks hn (k * n) v = (step hn)^[k] v := by
  induction k with
  | zero => simp [runTalks]
  | succ k ih =>
    rw [Nat.succ_mul, runTalks_add_of_dvd hn (dvd_mul_left n k) n v, ih,
      Function.iterate_succ_apply']
    rfl

/-- The color both participating cats leave talk `p` with (0-indexed). -/
def talkVal {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) (p : ℕ) : ZMod 3 :=
  runTalks hn (p + 1) v ⟨p % n, Nat.mod_lt p hn⟩

lemma talkVal_eq_neg_sum {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) (p : ℕ) :
    talkVal hn v p =
      -(runTalks hn p v ⟨p % n, Nat.mod_lt p hn⟩ +
        runTalks hn p v ⟨(p + 1) % n, Nat.mod_lt (p + 1) hn⟩) := by
  simp [talkVal, runTalks, talkAt]

lemma runTalks_succ_left {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) (p : ℕ) :
    runTalks hn (p + 1) v ⟨p % n, Nat.mod_lt p hn⟩ = talkVal hn v p := rfl

lemma runTalks_succ_right {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) (p : ℕ) :
    runTalks hn (p + 1) v ⟨(p + 1) % n, Nat.mod_lt (p + 1) hn⟩ = talkVal hn v p := by
  simp [talkVal, runTalks, talkAt]

lemma runTalks_succ_other {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 3) (p : ℕ) (k : Fin n)
    (hk1 : k.val ≠ p % n) (hk2 : k.val ≠ (p + 1) % n) :
    runTalks hn (p + 1) v k = runTalks hn p v k := by
  simp only [runTalks, talkAt]
  split_ifs with h
  · exfalso
    rcases h with h | h
    · exact hk1 (congrArg Fin.val h)
    · exact hk2 (congrArg Fin.val h)
  · rfl

/-! ### Explicit characterization of the first step -/

/-- State of every cat after `m` talks (`1 ≤ m < n`) during the first step. -/
lemma runTalks_first_step_state {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) :
    ∀ (m : ℕ), 1 ≤ m → (hmn : m < n) →
      runTalks (by omega) m v ⟨0, by omega⟩ = talkVal (by omega) v 0 ∧
      (∀ (k : ℕ), 1 ≤ k → (hk : k < m) →
        runTalks (by omega) m v ⟨k, by omega⟩ = talkVal (by omega) v k) ∧
      runTalks (by omega) m v ⟨m, hmn⟩ = talkVal (by omega) v (m - 1) ∧
      (∀ (k : ℕ), m < k → (hk : k < n) →
        runTalks (by omega) m v ⟨k, hk⟩ = v ⟨k, hk⟩) := by
  intro m hm hmn
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [Nat.zero_mod] using runTalks_succ_left (by omega : 0 < n) v 0
      · intro k hk1 hk2; omega
      · simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using
          runTalks_succ_right (by omega : 0 < n) v 0
      · intro k hk1 hk2
        have h := runTalks_succ_other (by omega : 0 < n) v 0 ⟨k, hk2⟩
          (by dsimp; omega)
          (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < n)]; omega)
        simpa [runTalks] using h
    · obtain ⟨h0, hmid, hlast, hrest⟩ := ih (by omega) (by omega)
      have hmod1 : m % n = m := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt hmn
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [runTalks_succ_other (by omega : 0 < n) v m ⟨0, by omega⟩
          (by dsimp; rw [hmod1]; omega) (by dsimp; rw [hmod2]; omega), h0]
      · intro k hk1 hk2
        by_cases hkm : k = m
        · subst hkm
          have h := runTalks_succ_left (by omega : 0 < n) v k
          simpa [hmod1] using h
        · rw [runTalks_succ_other (by omega : 0 < n) v m ⟨k, by omega⟩
            (by dsimp; rw [hmod1]; omega) (by dsimp; rw [hmod2]; omega)]
          exact hmid k hk1 (by omega)
      · have h := runTalks_succ_right (by omega : 0 < n) v m
        simpa [hmod2] using h
      · intro k hk1 hk2
        rw [runTalks_succ_other (by omega : 0 < n) v m ⟨k, hk2⟩
          (by dsimp; rw [hmod1]; omega) (by dsimp; rw [hmod2]; omega)]
        exact hrest k (by omega) hk2

/-- First talk of step 1: `c₀ = -(v₀ + v₁)`. -/
theorem talkVal_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) :
    talkVal (by omega) v 0 = -(v ⟨0, by omega⟩ + v ⟨1, by omega⟩) := by
  rw [talkVal_eq_neg_sum]
  have h1 : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt (by omega)
  simp [runTalks, h1]

/-- Middle talks of step 1 (`1 ≤ i < n - 1`): `cᵢ = -(cᵢ₋₁ + vᵢ₊₁)`. -/
theorem talkVal_first_step {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) :
    talkVal (by omega) v i =
      -(talkVal (by omega) v (i - 1) + v ⟨i + 1, hi2⟩) := by
  obtain ⟨_, _, hlast, hrest⟩ := runTalks_first_step_state hn v i hi1 (by omega)
  rw [talkVal_eq_neg_sum]
  have hmod1 : i % n = i := Nat.mod_eq_of_lt (by omega)
  have hmod2 : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hi2
  have hleft : runTalks (by omega) i v ⟨i % n, Nat.mod_lt i (by omega)⟩ =
      talkVal (by omega) v (i - 1) := by
    convert hlast using 2
    exact Fin.ext hmod1
  have hright : runTalks (by omega) i v ⟨(i + 1) % n, Nat.mod_lt (i + 1) (by omega)⟩ =
      v ⟨i + 1, hi2⟩ := by
    convert hrest (i + 1) (by omega) hi2 using 2
    exact Fin.ext hmod2
  rw [hleft, hright]

/-- Closing talk of step 1: `cₙ₋₁ = -(cₙ₋₂ + c₀)`. -/
theorem talkVal_last_first_step {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) :
    talkVal (by omega) v (n - 1) =
      -(talkVal (by omega) v (n - 2) + talkVal (by omega) v 0) := by
  obtain ⟨h0, _, hlast, _⟩ := runTalks_first_step_state hn v (n - 1) (by omega) (by omega)
  rw [talkVal_eq_neg_sum]
  have hmod1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : (n - 1 + 1) % n = 0 := by
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  have hleft : runTalks (by omega) (n - 1) v ⟨(n - 1) % n, Nat.mod_lt (n - 1) (by omega)⟩ =
      talkVal (by omega) v (n - 2) := by
    convert hlast using 2
    exact Fin.ext hmod1
  have hright : runTalks (by omega) (n - 1) v
      ⟨(n - 1 + 1) % n, Nat.mod_lt (n - 1 + 1) (by omega)⟩ =
      talkVal (by omega) v 0 := by
    convert h0 using 2
    exact Fin.ext hmod2
  rw [hleft, hright]

/-- After one step, cat `0` holds `cₙ₋₁`. -/
theorem step_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) :
    step (by omega) v ⟨0, by omega⟩ = talkVal (by omega) v (n - 1) := by
  unfold step
  have hne : n = (n - 1) + 1 := by omega
  have hstep : runTalks (by omega) n v = runTalks (by omega) ((n - 1) + 1) v :=
    congrArg (fun m => runTalks (by omega) m v) hne
  have h := runTalks_succ_right (by omega : 0 < n) v (n - 1)
  have hmod : (n - 1 + 1) % n = 0 := by rw [← hne, Nat.mod_self]
  rw [hstep]
  convert h using 2
  exact Fin.ext hmod.symm

/-- After one step, cat `k` (`1 ≤ k < n`) holds `cₖ`. -/
theorem step_of_pos {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k < n) :
    step (by omega) v ⟨k, hk2⟩ = talkVal (by omega) v k := by
  unfold step
  have hne : n = (n - 1) + 1 := by omega
  have hstep : runTalks (by omega) n v = runTalks (by omega) ((n - 1) + 1) v :=
    congrArg (fun m => runTalks (by omega) m v) hne
  by_cases hklast : k = n - 1
  · subst hklast
    have h := runTalks_succ_left (by omega : 0 < n) v (n - 1)
    have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hstep]
    convert h using 2
    exact Fin.ext hmod.symm
  · obtain ⟨_, hmid, _, _⟩ := runTalks_first_step_state hn v (n - 1) (by omega) (by omega)
    rw [hstep, runTalks_succ_other (by omega : 0 < n) v (n - 1) ⟨k, hk2⟩]
    · exact hmid k hk1 (by omega)
    · dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · dsimp; rw [← hne, Nat.mod_self]; omega

/-- After one step (for `n ≥ 2`), cat `0` and cat `n - 1` have the same color. -/
theorem step_zero_eq_last {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ZMod 3) :
    step (by omega) v ⟨0, by omega⟩ = step (by omega) v ⟨n - 1, by omega⟩ := by
  rw [step_zero hn v, step_of_pos hn v (n - 1) (by omega) (by omega)]

/-! ### Small circle sizes (`n ≤ 3`) -/

/-- A single cat only talks to itself, so its color never changes. -/
theorem step_eq_self_of_eq_one {n : ℕ} (hn : n = 1) (v : Fin n → ZMod 3) :
    step (by omega) v = v := by
  subst hn
  simp [step, runTalks, talkAt_self]

/-- For `n = 2`, any state with `v 0 = v 1` is fixed by `step`. -/
theorem step_eq_self_of_eq_two (v : Fin 2 → ZMod 3) (h : v 0 = v 1) :
    step (by omega) v = v := by
  have hc0 : talkVal (by omega) v 0 = v 0 := by
    rw [talkVal_zero (by omega) v]
    change -(v 0 + v 1) = v 0
    rw [← h]
    have h3 : (2 : ZMod 3) + 1 = 0 := by decide
    linear_combination -v 0 * h3
  have hc1 : talkVal (by omega) v 1 = v 0 := by
    have hlast : talkVal (by omega) v 1 = -(talkVal (by omega) v 0 + talkVal (by omega) v 0) :=
      talkVal_last_first_step (n := 2) (by omega) v
    rw [hlast, hc0]
    have h3 : (2 : ZMod 3) + 1 = 0 := by decide
    linear_combination -v 0 * h3
  funext i
  fin_cases i
  · exact (step_zero (by omega) v).trans hc1
  · exact (step_of_pos (by omega) v 1 (by omega) (by omega)).trans (hc1.trans h)

/-- For `n = 3`, any state with `v 0 = v 2` is fixed by `step`. -/
theorem step_eq_self_of_eq_three (v : Fin 3 → ZMod 3) (h : v 0 = v 2) :
    step (by omega) v = v := by
  have hc0 : talkVal (by omega) v 0 = -(v 0 + v 1) := talkVal_zero (by omega) v
  have hc1 : talkVal (by omega) v 1 = v 1 := by
    have hmid := talkVal_first_step (n := 3) (by omega) v 1 (by omega) (by omega)
    rw [hmid, hc0]
    change -(-(v 0 + v 1) + v 2) = v 1
    rw [← h]
    ring
  have hc2 : talkVal (by omega) v 2 = v 0 := by
    have hlast := talkVal_last_first_step (n := 3) (by omega) v
    rw [hlast, hc1, hc0]
    ring
  funext i
  fin_cases i
  · exact (step_zero (by omega) v).trans hc2
  · exact (step_of_pos (by omega) v 1 (by omega) (by omega)).trans hc1
  · exact (step_of_pos (by omega) v 2 (by omega) (by omega)).trans (hc2.trans h)

/-- For `1 ≤ n ≤ 3`, every state reached after one step is a fixed point of `step`. -/
theorem step_step_eq_step_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    (v : Fin n → ZMod 3) :
    step (by omega) (step (by omega) v) = step (by omega) v := by
  interval_cases n
  · exact step_eq_self_of_eq_one rfl _
  · exact step_eq_self_of_eq_two _ (step_zero_eq_last (by omega) v)
  · exact step_eq_self_of_eq_three _ (step_zero_eq_last (by omega) v)

end Cats
