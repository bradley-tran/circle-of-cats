import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.Iterate

/-!
# The problem

A literal transcription of `literatures/problem.md`. Everything else in this project is
proved about `Cats.run`, so this is the file to read to see *what* is being claimed.
-/

namespace Cats

/-- The color of a cat: white, red or green. -/
inductive Color
  | W | R | G
  deriving DecidableEq, Repr, Inhabited

namespace Color

/-- The color both cats have after talking: the third color if they differ, their common
color if they agree. -/
def meet : Color → Color → Color
  | W, W => W | R, R => R | G, G => G
  | W, R => G | R, W => G
  | W, G => R | G, W => R
  | R, G => W | G, R => W

/-- "If they have the same color, nothing happens." -/
theorem meet_self (a : Color) : meet a a = a := by cases a <;> rfl

/-- "When two cats of different colors talk with each other, they both change to third color." -/
theorem meet_eq_iff_of_ne {a b c : Color} (h : a ≠ b) : meet a b = c ↔ c ≠ a ∧ c ≠ b := by
  cases a <;> cases b <;> cases c <;> simp_all [meet]

/-- W, R, G as 0, 1, 2 modulo 3. -/
def toZMod : Color → ZMod 3
  | W => 0 | R => 1 | G => 2

/-- The inverse of `toZMod`. -/
def ofZMod (x : ZMod 3) : Color :=
  if x = 0 then W else if x = 1 then R else G

@[simp] theorem ofZMod_toZMod (a : Color) : ofZMod a.toZMod = a := by cases a <;> decide

@[simp] theorem toZMod_ofZMod (x : ZMod 3) : (ofZMod x).toZMod = x := by revert x; decide

theorem toZMod_injective : Function.Injective toZMod :=
  Function.LeftInverse.injective ofZMod_toZMod

/-- A talk is linear over `𝔽₃`: both cats leave with `-(a + b)`. -/
theorem toZMod_meet (a b : Color) : (meet a b).toZMod = -(a.toZMod + b.toZMod) := by
  cases a <;> cases b <;> decide

end Color

/-! ### The circle

The process is stated for an arbitrary type of colors and an arbitrary rule `mix`, because we
also want to run it on `ZMod 3`. The problem itself is the case `mix = Color.meet`. -/

section Circle

variable {α β : Type*} {n : ℕ}

/-- The right neighbour of cat `i`; the last cat's right neighbour is the first. -/
def next (i : Fin n) : Fin n := ⟨(i + 1) % n, Nat.mod_lt _ i.pos⟩

/-- Cat `i` talks with its right neighbour, and both leave with the color `mix` gives. -/
def talk (mix : α → α → α) (s : Fin n → α) (i : Fin n) : Fin n → α :=
  let c := mix (s i) (s (next i))
  Function.update (Function.update s i c) (next i) c

/-- One step: the 1st cat talks with the 2nd, the 2nd with the 3rd, …, the `n`-th with the 1st,
in this order. -/
def step (mix : α → α → α) (s : Fin n → α) : Fin n → α :=
  (List.finRange n).foldl (talk mix) s

/-- **The problem**: the colors of the `n` cats after `k` steps. -/
def run (k : ℕ) (s : Fin n → Color) : Fin n → Color :=
  (step Color.meet)^[k] s

/-- A talk between cats whose colors are written as elements of `ZMod 3`. -/
def mixZ (a b : ZMod 3) : ZMod 3 := -(a + b)

/-- Recoloring commutes with a talk whenever it commutes with the rule. -/
theorem comp_talk {mix : α → α → α} {mix' : β → β → β} {f : α → β}
    (hf : ∀ a b, f (mix a b) = mix' (f a) (f b)) (s : Fin n → α) (i : Fin n) :
    f ∘ talk mix s i = talk mix' (f ∘ s) i := by
  simp only [talk, Function.comp_update, hf, Function.comp_apply]

theorem comp_step {mix : α → α → α} {mix' : β → β → β} {f : α → β}
    (hf : ∀ a b, f (mix a b) = mix' (f a) (f b)) (s : Fin n → α) :
    f ∘ step mix s = step mix' (f ∘ s) := by
  unfold step
  induction List.finRange n generalizing s with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, ih, comp_talk hf]

theorem comp_iterate_step {mix : α → α → α} {mix' : β → β → β} {f : α → β}
    (hf : ∀ a b, f (mix a b) = mix' (f a) (f b)) (k : ℕ) (s : Fin n → α) :
    f ∘ (step mix)^[k] s = (step mix')^[k] (f ∘ s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, comp_step hf]

end Circle

/-! ### The examples from the problem statement -/

example : List.ofFn (run 1 ![.G, .R, .R]) = [.R, .G, .R] := by decide

example : List.ofFn (run 4 ![.W, .R, .W, .R, .W]) = [.G, .G, .G, .W, .G] := by decide

end Cats
