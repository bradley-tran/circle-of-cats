module

public import Cats.Power
public import Cats.Recurrence

/-! # Correctness of the Circle of Cats solver

Simulate one round, extend the resulting window to `2d - 1` samples, and
compute the jump weights once. All cats use the same weights.
-/

@[expose] public section

namespace Cats

variable {m : ℕ}

/-- Store talks zero through `t` in order. The right input comes from the
initial state up to the first wraparound, then from the stored results. -/
def history (v : State (m + 2)) : ℕ → Array Color
  | 0 => #[mix (v (pos _ 0)) (v (pos _ 1))]
  | t + 1 =>
    let a := history v t
    let right := if t < m then v (pos _ (t + 2)) else entry a (t - m)
    a.push (mix (entry a t) right)

@[simp] theorem history_size (v : State (m + 2)) (t : ℕ) :
    (history v t).size = t + 1 := by
  induction t <;> simp_all [history]

theorem history_correct (v : State (m + 2)) (t i : ℕ) (hi : i ≤ t) :
    entry (history v t) i = result v i := by
  induction t generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ t ih =>
    rw [history]
    simp only [entry, Array.getElem?_push, history_size]
    split
    · subst i
      change mix (entry (history v t) t)
        (if t < m then v (pos _ (t + 2)) else entry (history v t) (t - m)) = _
      rw [ih t le_rfl]
      split
      · exact (result_initial v t ‹_›).symm
      · rw [ih _ (by omega)]
        have h := result_recurrence v (t - m)
        rw [show t - m + (m + 1) = t + 1 by omega, show t - m + m = t by omega] at h
        exact h.symm
    · exact ih i (by omega)

/-- Drop talk zero and retain exactly `2d - 1` consecutive results. -/
def samples (v : State (m + 2)) : Array Color :=
  let a := history v (2 * m + 1)
  Array.ofFn fun i : Fin (2 * m + 1) ↦ entry a (i.val + 1)

theorem samples_correct (v : State (m + 2)) (i : ℕ) (hi : i < 2 * m + 1) :
    entry (samples v) i = stream v i := by
  simp only [samples, entry, Array.getElem?_ofFn, hi, dite_true, Option.getD_some]
  exact history_correct v _ _ hi

/-- Dot product with the `j`-th window. -/
def readWindow (m : ℕ) (r a : Array Color) (j : ℕ) : Color :=
  ∑ i ∈ Finset.range (m + 1), entry r i * entry a (i + j)

theorem readWindow_correct (v : State (m + 2)) (N j : ℕ) (hj : j ≤ m) :
    readWindow m (weights m N) (samples v) j = stream v (N + j) := by
  rw [← jump (stream_recurrence v) N j, ← weights_correct]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeff_pack, ite_eq_left hi, samples_correct _ _ (by omega)]

/-- Jump over the remaining `k` rounds after the first. -/
def solvePositive (v : State (m + 2)) (k : ℕ) : Vector Color (m + 2) :=
  let r := weights m (k * (m + 2))
  let a := samples v
  Vector.ofFn fun i ↦ readWindow m r a (offset i)

/-- The executable solver also handles zero rounds and singleton circles. -/
def solve {n : ℕ} (v : State n) (k : ℕ) : Vector Color n :=
  match n, v, k with
  | 0, v, _ => Vector.ofFn v
  | 1, v, _ => Vector.ofFn v
  | _ + 2, v, 0 => Vector.ofFn v
  | _ + 2, v, k + 1 => solvePositive v k

/-- For every nonempty circle, starting configuration and number of rounds,
the solver agrees with performing the talks in sequence. -/
theorem solve_correct {n : ℕ} [NeZero n] (v : State n) (k : ℕ) :
    solve v k = Vector.ofFn (after v k) := by
  rcases n with _ | _ | m
  · exact (NeZero.ne 0 rfl).elim
  · rw [after_one_cat]
    rfl
  cases k with
  | zero => simp [solve, after, play]
  | succ k =>
    rw [solve, solvePositive]
    apply congrArg Vector.ofFn
    funext i
    exact (readWindow_correct v (k * (m + 2)) _ (offset_le i)).trans (after_eq_stream v k i).symm

end Cats
