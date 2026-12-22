module

public import Mathlib.Data.ZMod.Basic

/-! # Sequential talks in a circle

Cats and talks are numbered from zero. At time `t` the two participants are
`t % n` and `(t + 1) % n`. A round consists of exactly `n` such updates.
-/

@[expose] public section

namespace Cats

/-- White, red and green are represented by 0, 1 and 2 respectively. -/
abbrev Color := ZMod 3

abbrev State (n : ℕ) := Fin n → Color

def mix (a b : Color) : Color := -(a + b)

/-- This arithmetic rule preserves equal colors and gives the unique third
color when the inputs differ. -/
theorem mix_spec (a b c : Color) :
    mix a b = c ↔ if a = b then c = a else c ≠ a ∧ c ≠ b := by
  revert a b c
  decide

@[simp] theorem mix_self (a : Color) : mix a a = a :=
  (mix_spec ..).mpr (by simp)

variable {n : ℕ} [NeZero n]

def pos (n : ℕ) [NeZero n] (t : ℕ) : Fin n :=
  ⟨t % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Perform a single talk, reading both colors before writing either. -/
def talk (v : State n) (t : ℕ) : State n :=
  let i := pos n t
  let j := pos n (t + 1)
  fun x ↦ if x = i ∨ x = j then mix (v i) (v j) else v x

/-- The reference simulation after a given number of individual talks. -/
def play (v : State n) : ℕ → State n
  | 0 => v
  | t + 1 => talk (play v t) t

/-- The required output after `k` complete rounds. -/
def after (v : State n) (k : ℕ) : State n := play v (k * n)

theorem after_one_cat (v : State 1) (k : ℕ) : after v k = v := by
  simp only [after, mul_one]
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    rw [play, ih]
    simp [talk, Subsingleton.elim (pos 1 k) i, Subsingleton.elim (pos 1 (k + 1)) i]

/-- The result of talk `t`, held by both its participants. -/
def result (v : State n) (t : ℕ) : Color :=
  mix (play v t (pos n t)) (play v t (pos n (t + 1)))

theorem play_right (v : State n) (t : ℕ) :
    play v (t + 1) (pos n (t + 1)) = result v t := by
  simp [play, talk, result]

/-- During the first lap, cats ahead of the current pair still have their
starting colors. -/
theorem play_initial (v : State n) (t j : ℕ) (ht : t < j) (hj : j < n) :
    play v t (pos n j) = v (pos n j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hne (i : ℕ) (hi : i < j) : pos n j ≠ pos n i := by
      intro he
      have hval := congrArg Fin.val he
      simp only [pos, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (hi.trans hj)] at hval
      exact hi.ne hval.symm
    rw [play]
    simpa only [talk, hne t (by omega), hne (t + 1) ht, or_self, ite_false] using
      ih (by omega)

private theorem pos_ne (t j : ℕ) (hj : 0 < j) (hlt : j < n) :
    pos n t ≠ pos n (t + j) := by
  intro h
  have he : t + 0 ≡ t + j [MOD n] := congrArg Fin.val h
  have hmod := Nat.ModEq.add_left_cancel' t he
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at hmod
  exact hj.ne hmod

/-- After a cat talks on the left, its color persists until it next talks
on the right. This includes the case of two cats, with no intervening talk. -/
theorem play_left (v : State n) (t j : ℕ) (hj : 0 < j) (hlt : j < n) :
    play v (t + j) (pos n t) = result v t := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      simp [play, talk, result]
    rw [← Nat.add_assoc, play]
    have h₁ := pos_ne t j (by omega) (by omega : j < n)
    have h₂ := pos_ne t (j + 1) (by omega) hlt
    simp only [talk, Nat.add_assoc, h₁, h₂, or_self, ite_false]
    exact ih (by omega) (by omega)

end Cats
