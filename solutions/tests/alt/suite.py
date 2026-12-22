#!/usr/bin/env python3
"""Test suite for the alternative problem: the cats stand in a line, and the nth
cat never talks with the 1st (1 <= n <= 10^6, 1 <= k <= 1e9).

    python3 tests/alt/suite.py build            # generate tests/alt/data/NN.{in,out}, verified
    python3 tests/alt/suite.py check [SRC]      # run SRC (default solution-alt-hessenberg.cpp), timed
    python3 tests/alt/suite.py stress [ITERS]   # random small cases: solution vs brute force
    python3 tests/alt/suite.py gen PATTERN N K [SEED]   # print one generated input

Generation, running and cross-checking are shared with tests/suite.py; only the
brute force (tests/alt/brute.cpp), the reference solution and the test plan differ.
"""
import os
import random
import sys

sys.dont_write_bytecode = True  # tests/__pycache__ is tracked, leave it alone
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import suite  # noqa: E402
from suite import MAX_K, MAX_N  # noqa: E402

ALT = os.path.dirname(os.path.abspath(__file__))

suite.__doc__ = __doc__
suite.DATA = os.path.join(ALT, "data")
suite.BUILD = os.path.join(ALT, "build")
suite.SOLUTION = os.path.join(suite.ROOT, "solution-alt-hessenberg.cpp")
suite.BRUTE = os.path.join(ALT, "brute.cpp")
# The Hessenberg solution runs its powering on the Cassini solution's scalar
# NTT: about 11 s at n = 500 000 and 22 s at n = 10^6.
suite.TIME_LIMIT = 30.0


def plan():
    """The fixed test set: (pattern, n, k, seed)."""
    rng = random.Random(20260930)
    t = [
        ("lit:GRR", 3, 1, 0),  # the original samples, under the line rules
        ("lit:WRWRW", 5, 4, 0),
        ("lit:G", 1, MAX_K, 0),  # n = 1: no talks at all
        ("random", 2, 1, 1),
        ("lit:WR", 2, MAX_K, 0),
        ("lit:RG", 2, 2, 0),
        ("random", 3, MAX_K, 1),
        ("alt", 4, MAX_K - 1, 0),
    ]
    # tiny n, huge k: brute force handles these through cycle detection
    for i in range(8):
        t.append(("random", rng.randint(4, 13), rng.randint(1, MAX_K), i))
    t += [
        ("random", 100, rng.randint(1, MAX_K), 0),
        ("random", 1000, 1000, 0),
        ("random", 1000, rng.randint(1, MAX_K), 0),
        # the zero eigenvalue has multiplicity ceil((n-1)/2) in a single Jordan
        # block, so the reachable states shrink for 2500 steps: k around that,
        # fully brute-force checked
        ("random", 5000, 2499, 0),
        ("random", 5000, 2500, 0),
        ("random", 5000, 2501, 0),
        ("random", 5000, 5000, 0),
        ("random", 5000, rng.randint(1, MAX_K), 0),
        ("random", 50000, MAX_K, 0),
        # base-3 splits of the composition with t (d = n - 1 = 3^m and neighbours)
        ("random", 3**9, MAX_K, 0),
        ("random", 3**9 + 1, MAX_K, 0),
        ("random", 3**9 + 2, MAX_K, 0),
        # NTT length boundaries: 2d - 1 against 2^18
        ("random", 2**17 + 1, MAX_K, 0),
        ("random", 2**17 + 2, MAX_K, 0),
        # n = 500 000, small k: the early exits and fully brute-force checked
        ("random", 500000, 1, 0),
        ("random", 500000, 2, 0),
        ("random", 500000, 800, 0),
        ("one_off", 500000, 500, 0),
        # n = 500 000, large k
        ("random", 500000, MAX_K, 0),
        ("random", 500000, MAX_K - 1, 0),
        ("random", 500000, 3**18, 0),
        ("random", 500000, 3**18 + 1, 0),
        ("same:W", 500000, MAX_K, 0),
        ("same:G", 500000, MAX_K, 0),
        ("alt:WR", 500000, MAX_K, 0),
        ("one_off", 500000, MAX_K, 0),
        ("periodic:3", 500000, MAX_K, 0),
        ("sparse:1000", 500000, rng.randint(1, MAX_K), 1),
    ]
    t += [
        ("random", MAX_N, 400, 0),  # fully brute-force checked
        ("random", MAX_N, MAX_K, 0),
        ("sparse:1000", MAX_N - 1, rng.randint(1, MAX_K), 2),
    ]
    return t


suite.plan = plan

if __name__ == "__main__":
    sys.exit(suite.main(sys.argv))
