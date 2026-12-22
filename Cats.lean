module

public import Cats.Convolution

/-! # Circle of Cats

`Cats.solve_correct` verifies the executable solver against the sequential
simulation. `Cats.convolution_correct` also verifies the cyclic convolution
formula used to reconstruct the output in the contest solution.
-/

open Cats

-- The two examples in literatures/problem.md, using W = 0, R = 1, G = 2.
example : solve ![2, 1, 1] 1 = #v[1, 2, 1] := by
  rw [solve_correct]
  decide

example : solve ![0, 1, 0, 1, 0] 4 = #v[2, 2, 2, 0, 2] := by
  rw [solve_correct]
  decide

-- A singleton never changes. With two cats, both reduction updates
-- target the same coefficient.
example : solve ![2] 1000000000 = #v[2] := by decide

example : solve ![1, 2] 2 = #v[0, 0] := by
  rw [solve_correct]
  decide
