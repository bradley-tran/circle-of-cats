module

public import Cats.Model
public import Cats.Talks
public import Cats.PolyRing
public import Cats.RingEquiv
public import Cats.CharPoly

set_option linter.style.header false

/-!
# Concrete Sanity Checks from `docs/problem.md`

This file checks the two sample test cases from the problem statement directly against the
formalized color model (`stepColor`), as well as small concrete instances of the `ZMod 3`
step operator and `binomMod3`.
-/

@[expose] public section

namespace Cats

open Color

/-- Example 1 from `docs/problem.md`: `n = 3, k = 1, GRR ↦ RGR`. -/
theorem example1 :
    stepColor (by omega : 0 < 3) ![G, R, R] = ![R, G, R] := by
  decide

/-- Example 2 from `docs/problem.md`: `n = 5, k = 4, WRWRW ↦ GGGWG`. -/
theorem example2 :
    (stepColor (by omega : 0 < 5))^[4] ![W, R, W, R, W] = ![G, G, G, W, G] := by
  decide

/-- For `n = 3`, `RGR` is a fixed point (illustrating `step_step_eq_step_of_le_three`). -/
theorem example1_fixed :
    (stepColor (by omega : 0 < 3))^[10] ![G, R, R] = ![R, G, R] := by
  decide

/-- Concrete sanity checks for `binomMod3`. -/
theorem binomMod3_examples :
    binomMod3 5 2 = 1 ∧ binomMod3 4 2 = 0 ∧ binomMod3 8 4 = 1 := by
  simp only [binomMod3_eq]
  decide

end Cats
