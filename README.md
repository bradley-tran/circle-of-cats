# Circle of Cats in Lean 4

[`Cats.solve_correct`](Cats/Solver.lean) proves that the executable solver
returns the same colors as performing all the talks in the
[problem statement](literatures/problem.md) in order. It covers every
nonempty circle and every natural number of rounds, including zero.

```lean
theorem solve_correct {n : ℕ} [NeZero n] (v : State n) (k : ℕ) :
    solve v k = Vector.ofFn (after v k)
```

## Check the proof

From the repository root, run `lake exe cache get` on a fresh checkout,
then `lake build`. The build checks both problem examples in
[`Cats.lean`](Cats.lean). To try the solver in a Lean file, use white = 0,
red = 1 and green = 2.

```lean
import Cats

#eval Cats.solve ![0, 1, 0, 1, 0] 4  -- #v[2, 2, 2, 0, 2] (GGGWG)
#print axioms Cats.solve_correct
#print axioms Cats.convolution_correct
```

## How the proof works

The proof follows [the pure software solution](solutions/solution-pure.cpp).
[The simulation](Cats/Basic.lean) updates both participants of talk `t`
at positions `t % n` and `(t + 1) % n`. The theorem `mix_spec` checks that
`-(a + b)` in `ZMod 3` implements the color rule.

For at least two cats, write `n = m + 2` and `d = m + 1`.

1. [Track each cat's last talk](Cats/Recurrence.lean). The left cat just
   talked and the right cat last talked `d` talks ago. After dropping talk
   zero, the results satisfy `a[t+d] = -(a[t+d-1] + a[t])`.
2. [Jump ahead](Cats/Polynomial.lean). For `k ≥ 1`, set `N = (k-1)n`.
   The coefficients of `X^N mod (X^d + X^(d-1) + 1)` turn any window of
   `d` terms into the term `N` positions from its start.
3. [Compute the coefficients](Cats/Power.lean). Each base-3 digit moves
   coefficient `i` to `3i + digit`, then a descending pass reduces the
   high powers. Both subtractions still apply when `d = 1`.
4. [Read the answer](Cats/Solver.lean). The first `2d - 1` results of the
   shifted sequence suffice for all `d` dot products. Cat zero shares
   the last cat's color.

[`Cats.convolution_correct`](Cats/Convolution.lean) proves that the same
answers can be read from a cyclic convolution of length at least `2d - 1`
modulo `998244353` for up to a million cats. Lean computes the dot products
directly, so reconstructing the full vector takes quadratic time. The
proof covers the mathematics of the convolution and leaves the C++ number
theoretic transform and machine arithmetic unverified.
