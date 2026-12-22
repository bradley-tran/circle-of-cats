module

public import Cats.Basic

/-! # From talks to a recurrence

Write `n = m + 2` and `d = m + 1` so the order `d` is positive even for two cats.
After each round, cats 1 through `d` hold a window of `d` consecutive results.
Cat 0 holds the last entry in the same window.
-/

@[expose] public section

namespace Cats

variable {m : ℕ} (v : State (m + 2))

/-- Skip talk zero so the first window starts at index zero. -/
def stream (j : ℕ) : Color := result v (j + 1)

/-- Before the first wraparound, the right input is an original color. -/
theorem result_initial (i : ℕ) (hi : i < m) :
    result v (i + 1) = mix (result v i) (v (pos (m + 2) (i + 2))) := by
  rw [result, play_right, play_initial v (i + 1) (i + 2) (by omega) (by omega)]

/-- At talk `t + d` the left cat has just talked and the right cat still
holds the result of talk `t`. -/
theorem result_recurrence (t : ℕ) :
    result v (t + (m + 1)) = mix (result v (t + m)) (result v t) := by
  have wrap : pos (m + 2) (t + (m + 1) + 1) = pos (m + 2) t := by
    apply Fin.ext
    simp [pos, Nat.add_assoc]
  rw [result, wrap, play_left v t (m + 1) (by omega) (by omega), ← Nat.add_assoc, play_right]

theorem stream_recurrence (j : ℕ) :
    stream v (j + (m + 1)) = -(stream v (j + m) + stream v j) := by
  unfold stream
  rw [show j + (m + 1) + 1 = (j + 1) + (m + 1) by omega, result_recurrence,
    show j + 1 + m = j + m + 1 by omega]
  rfl

/-- Position of a cat in the output window, counting from cat 1. -/
def offset (i : Fin (m + 2)) : ℕ := if i.val = 0 then m else i.val - 1

theorem offset_le (i : Fin (m + 2)) : offset i ≤ m := by
  unfold offset
  split <;> omega

/-- Locate each cat's last talk, including the wraparound talk for cat 0. -/
theorem after_eq_stream (k : ℕ) (i : Fin (m + 2)) :
    after v (k + 1) i = stream v (k * (m + 2) + offset i) := by
  unfold after stream offset
  split
  · rename_i hi
    have last : (k + 1) * (m + 2) = k * (m + 2) + m + 1 + 1 := by
      rw [Nat.succ_mul]
      omega
    have hpos : i = pos (m + 2) ((k + 1) * (m + 2)) := by
      apply Fin.ext
      simp [hi, pos]
    rw [hpos, last, play_right]
  · rename_i hi
    have hpos : pos (m + 2) (k * (m + 2) + i.val) = i := by
      apply Fin.ext
      change (k * (m + 2) + i.val) % (m + 2) = i.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have h := play_left v (k * (m + 2) + i.val) (m + 2 - i.val) (by omega) (by omega)
    rw [hpos, show k * (m + 2) + i.val + (m + 2 - i.val) = (k + 1) * (m + 2) by
      rw [Nat.succ_mul]
      omega] at h
    rw [show k * (m + 2) + (i.val - 1) + 1 = k * (m + 2) + i.val by omega]
    exact h

end Cats
