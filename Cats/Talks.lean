import Cats.Basic

/-!
# One talk at a time

Number all talks of the whole process consecutively and let `out p` be the color both cats
leave talk `p` with. With `n = d + 1` cats, from the end of the first step on

  `out p = mix (out (p - 1)) (out (p - d))`,

so the circle is gone and the process is a single recurrence (`out_succ`). The colors after a
step are a window of that sequence (`iterate_step_cat`, `iterate_step_zero`).

None of this needs any algebra, so `mix` is arbitrary.
-/

namespace Cats

variable {α : Type*} {d : ℕ}

/-- The cat that is the left one in talk number `p`. -/
abbrev cat (d p : ℕ) : Fin (d + 1) := Fin.ofNat (d + 1) p

theorem cat_add_period (p : ℕ) : cat d (p + (d + 1)) = cat d p := by
  ext; simp [cat]

theorem cat_ne {p q : ℕ} (h : p < q) (h' : q < p + (d + 1)) : cat d p ≠ cat d q := by
  intro e
  have e : p % (d + 1) = q % (d + 1) := by simpa [cat] using congrArg Fin.val e
  have := (Nat.modEq_iff_dvd' h.le).1 e
  have := Nat.le_of_dvd (by omega) this
  omega

theorem next_cat (p : ℕ) : next (cat d p) = cat d (p + 1) := by
  ext; simp [cat, next]

theorem cat_val (i : Fin (d + 1)) : cat d i = i := by
  ext; simp [cat]

/-- The state after the first `p` talks. -/
def talks (mix : α → α → α) (s : Fin (d + 1) → α) : ℕ → Fin (d + 1) → α
  | 0 => s
  | p + 1 => talk mix (talks mix s p) (cat d p)

theorem finRange_eq_map_cat : List.finRange (d + 1) = (List.range (d + 1)).map (cat d) := by
  apply List.ext_getElem
  · simp
  · intro i h _
    ext
    simp only [List.length_finRange] at h
    simp [cat, Nat.mod_eq_of_lt h]

theorem step_talks (mix : α → α → α) (s : Fin (d + 1) → α) (k : ℕ) :
    step mix (talks mix s ((d + 1) * k)) = talks mix s ((d + 1) * (k + 1)) := by
  have key : ∀ m, (List.range m).foldl (fun t p => talk mix t (cat d p))
      (talks mix s ((d + 1) * k)) = talks mix s ((d + 1) * k + m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hc : cat d ((d + 1) * k + m) = cat d m := by ext; simp [cat]
      rw [List.range_succ, List.foldl_append, ih, ← Nat.add_assoc, talks, hc]
      rfl
  rw [step, finRange_eq_map_cat, List.foldl_map, key, Nat.mul_succ]

/-- `k` steps are `n * k` talks. -/
theorem iterate_step (mix : α → α → α) (s : Fin (d + 1) → α) (k : ℕ) :
    (step mix)^[k] s = talks mix s ((d + 1) * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_talks]

/-- The color both cats leave talk `p` with. -/
def out (mix : α → α → α) (s : Fin (d + 1) → α) (p : ℕ) : α :=
  talks mix s (p + 1) (cat d p)

variable {mix : α → α → α} {s : Fin (d + 1) → α}

theorem out_eq (p : ℕ) :
    out mix s p = mix (talks mix s p (cat d p)) (talks mix s p (cat d (p + 1))) := by
  rw [out, talks, talk, ← next_cat]
  by_cases h : cat d p = next (cat d p)
  · rw [← h, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_self]

theorem talks_succ_right (p : ℕ) : talks mix s (p + 1) (cat d (p + 1)) = out mix s p := by
  rw [out_eq, talks, talk, next_cat, Function.update_self]

theorem talks_succ_of_ne (p : ℕ) {i : Fin (d + 1)} (h : i ≠ cat d p) (h' : i ≠ cat d (p + 1)) :
    talks mix s (p + 1) i = talks mix s p i := by
  rw [talks, talk, next_cat, Function.update_of_ne h', Function.update_of_ne h]

/-- Every cat holds the result of its latest talk, or its starting color if it hasn't talked
yet. The cat `j` places right of the current one last talked `n - j` talks ago. -/
theorem talks_succ_cat (p j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) :
    talks mix s (p + 1) (cat d (p + 1 + j)) =
      if p + j < d then s (cat d (p + 1 + j)) else out mix s (p + j - d) := by
  induction p generalizing j with
  | zero =>
    rcases hjd.eq_or_lt with rfl | hlt
    · have : cat j (0 + 1 + j) = cat j 0 := by
        rw [show 0 + 1 + j = 0 + (j + 1) by omega, cat_add_period]
      rw [this, ite_eq_right (by omega)]
      simp [out]
    · rw [ite_eq_left (by omega), talks_succ_of_ne _ (cat_ne (by omega) (by omega)).symm
        (cat_ne (by omega) (by omega)).symm]
      rfl
  | succ p ih =>
    rcases hjd.eq_or_lt with rfl | hlt
    · have : cat j (p + 1 + 1 + j) = cat j (p + 1) := by
        rw [show p + 1 + 1 + j = p + 1 + (j + 1) by omega, cat_add_period]
      rw [this, ite_eq_right (by omega), Nat.add_sub_cancel]
      rfl
    · rw [talks_succ_of_ne _ (cat_ne (by omega) (by omega)).symm
        (cat_ne (by omega) (by omega)).symm, show p + 1 + 1 + j = p + 1 + (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), show p + (j + 1) = p + 1 + j by omega]

/-- The very first talk. -/
theorem out_zero : out mix s 0 = mix (s (cat d 0)) (s (cat d 1)) := out_eq 0

/-- Talk `p + 1`: the left cat comes from talk `p`; the right cat still has its starting color
during the first step, and afterwards comes from talk `p + 1 - d`. -/
theorem out_succ (hd : 1 ≤ d) (p : ℕ) :
    out mix s (p + 1) = mix (out mix s p)
      (if p + 1 < d then s (cat d (p + 2)) else out mix s (p + 1 - d)) := by
  rw [out_eq, talks_succ_right, talks_succ_cat p 1 le_rfl hd]

/-- After `k + 1` steps, cat `j ≥ 1` holds the result of talk `n * k + j`. -/
theorem iterate_step_cat (k j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) :
    (step mix)^[k + 1] s (cat d j) = out mix s ((d + 1) * k + j) := by
  have h := talks_succ_cat (mix := mix) (s := s) ((d + 1) * k + d) j hj hjd
  have hc : cat d ((d + 1) * k + d + 1 + j) = cat d j := by
    ext; simp [cat, Nat.add_assoc, ← Nat.mul_succ]
  rw [hc, ite_eq_right (by omega), show (d + 1) * k + d + j - d = (d + 1) * k + j by omega] at h
  rw [iterate_step, ← h]
  rfl

/-- After `k + 1` steps, cat 0 has the same color as cat `n - 1`. -/
theorem iterate_step_zero (k : ℕ) :
    (step mix)^[k + 1] s (cat d 0) = out mix s ((d + 1) * k + d) := by
  have h := talks_succ_right (mix := mix) (s := s) ((d + 1) * k + d)
  have hc : cat d ((d + 1) * k + d + 1) = cat d 0 := by
    ext; simp [cat, Nat.add_assoc, ← Nat.mul_succ]
  rw [hc] at h
  rw [iterate_step, ← h]
  rfl

end Cats
