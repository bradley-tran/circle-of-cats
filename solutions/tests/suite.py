#!/usr/bin/env python3
"""Test suite for the "cats in a circle" problem (1 <= n <= 10^6, 1 <= k <= 1e9).

    python3 tests/suite.py build            # generate tests/data/NN.{in,out}, verified
    python3 tests/suite.py check [SRC]      # run SRC (default solution.cpp) on tests/data, timed
    python3 tests/suite.py stress [ITERS]   # random small cases: solution vs brute force
    python3 tests/suite.py gen PATTERN N K [SEED]   # print one generated input

Expected outputs come from solution.cpp and are cross-checked, per test:
  * brute force (tests/brute.cpp) directly, when n <= 13 (cycle detection makes
    any k cheap) or n*k is small enough to simulate;
  * otherwise brute force for the last few steps: brute(j, sol(k-j)) == sol(k);
  * and step splitting: sol(k2, sol(k1)) == sol(k) for a random k1 + k2 = k.
"""
import os
import random
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TESTS = os.path.join(ROOT, "tests")
DATA = os.path.join(TESTS, "data")
BUILD = os.path.join(TESTS, "build")
SOLUTION = os.path.join(ROOT, "solution.cpp")  # reference for build and stress
BRUTE = os.path.join(TESTS, "brute.cpp")

MAX_N = 10**6
MAX_K = 10**9
BRUTE_BUDGET = 4 * 10**8  # n*k talks the brute force may simulate
TIME_LIMIT = 2.0  # seconds; only used to flag slow tests in `check`

# ---------------------------------------------------------------- generation


def gen_colors(pattern, n, rng):
    """Initial colors for one of the named patterns."""
    kind, _, arg = pattern.partition(":")
    if kind == "lit":
        assert len(arg) == n
        return arg
    if kind == "random":
        return "".join(rng.choice("WRG") for _ in range(n))
    if kind == "same":
        return arg * n
    if kind == "two":
        return "".join(rng.choice(arg) for _ in range(n))
    if kind == "alt":
        return ((arg or "WR") * (n // 2 + 1))[:n]
    if kind == "one_off":  # all W, one cat of another color
        s = ["W"] * n
        s[rng.randrange(n)] = rng.choice("RG")
        return "".join(s)
    if kind == "periodic":  # random block of length arg, repeated
        block = "".join(rng.choice("WRG") for _ in range(int(arg)))
        return (block * (n // len(block) + 1))[:n]
    if kind == "sparse":  # mostly W, each cat non-W with probability 1/arg
        p = int(arg)
        return "".join(rng.choice("RG") if rng.randrange(p) == 0 else "W" for _ in range(n))
    raise ValueError(f"unknown pattern {pattern!r}")


def make_input(pattern, n, k, seed):
    assert 1 <= n <= MAX_N and 1 <= k <= MAX_K, (n, k)
    rng = random.Random(f"{pattern}/{n}/{k}/{seed}")
    return f"{n} {k}\n{gen_colors(pattern, n, rng)}\n"


def plan():
    """The fixed test set: (pattern, n, k, seed)."""
    rng = random.Random(20260929)
    OLD_N = 500000  # previous maximum; tests 01-46 were built against it
    t = [
        ("lit:GRR", 3, 1, 0),  # samples
        ("lit:WRWRW", 5, 4, 0),
        ("lit:G", 1, MAX_K, 0),  # n = 1: a cat talking to itself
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
        ("random", 5000, rng.randint(1, MAX_K), 0),
        ("random", 50000, MAX_K, 0),  # old maximum
        # n = OLD_N, small k: fully brute-force checked
        ("random", OLD_N, 1, 0),
        ("random", OLD_N, 2, 0),
        ("random", OLD_N, 800, 0),
        ("one_off", OLD_N, 500, 0),
        # n = OLD_N, large k
        ("random", OLD_N, MAX_K, 0),
        ("random", OLD_N, MAX_K - 1, 0),
        ("random", OLD_N, 999999937, 0),
        ("random", OLD_N, 3**18, 0),
        ("random", OLD_N, 3**18 + 1, 0),
        ("random", OLD_N, rng.randint(1, MAX_K), 1),
        ("same:W", OLD_N, MAX_K, 0),
        ("same:G", OLD_N, MAX_K, 0),
        ("alt:WR", OLD_N, MAX_K, 0),
        ("alt:RG", OLD_N, 123456789, 0),
        ("one_off", OLD_N, MAX_K, 0),
        ("two:RG", OLD_N, MAX_K, 0),
        ("periodic:3", OLD_N, MAX_K, 0),
        ("periodic:7", OLD_N, 987654321, 0),
        ("sparse:1000", OLD_N, MAX_K, 0),
        # other large n: odd size, NTT length boundaries (2d-1 vs 2^19), powers of 3
        ("random", OLD_N - 1, MAX_K, 0),
        ("random", 262145, MAX_K, 0),
        ("random", 262146, MAX_K, 0),
        ("random", 3**11, MAX_K, 0),
        ("random", 3**11 + 1, MAX_K, 0),
        ("random", rng.randint(OLD_N // 2, OLD_N), rng.randint(1, MAX_K), 2),
    ]
    # n > OLD_N
    t += [
        ("random", MAX_N, 400, 0),  # fully brute-force checked
        ("random", MAX_N, MAX_K, 0),
        ("random", MAX_N, 774840978, 0),  # k-1 = 1222...2 in base 3: most NTTs for base-3 powering
        ("random", 524289, 3**18, 0),  # largest n whose 2d-1 fits an NTT of length 2^20
        ("sparse:1000", MAX_N - 1, rng.randint(1, MAX_K), 3),
    ]
    return t


# ---------------------------------------------------------------- running


def compile_cpp(src, name):
    os.makedirs(BUILD, exist_ok=True)
    exe = os.path.join(BUILD, name)
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["g++", "-O2", "-std=c++17", "-o", exe, src], check=True)
    return exe


def run(exe, inp):
    t0 = time.perf_counter()
    p = subprocess.run([exe], input=inp.encode(), capture_output=True, timeout=60)
    dt = time.perf_counter() - t0
    if p.returncode != 0:
        raise RuntimeError(f"{os.path.basename(exe)} exited {p.returncode}: {p.stderr.decode()[:300]}")
    return p.stdout.decode().strip(), dt


def parse(inp):
    head, s = inp.split("\n")[:2]
    n, k = map(int, head.split())
    return n, k, s


def brute_ok(n, k):
    return n <= 13 or n * k <= BRUTE_BUDGET


def validate(inp, out, sol, brute, rng):
    """Cross-check sol's answer `out`; returns a list of checks performed."""
    n, k, _ = parse(inp)
    assert len(out) == n and set(out) <= set("WRG"), "malformed output"
    done = []
    if brute_ok(n, k):
        exp, _ = run(brute, inp)
        assert out == exp, "differs from brute force"
        done.append("brute")
        return done
    # last j steps by brute force
    j = min(k - 1, max(1, BRUTE_BUDGET // (4 * n)), 50)
    prev, _ = run(sol, f"{n} {k - j}\n{parse(inp)[2]}\n")
    exp, _ = run(brute, f"{n} {j}\n{prev}\n")
    assert out == exp, f"brute({j}, sol(k-{j})) != sol(k)"
    done.append(f"brute-tail({j})")
    # split k = k1 + k2
    k1 = rng.randint(1, k - 1)
    a, _ = run(sol, f"{n} {k1}\n{parse(inp)[2]}\n")
    b, _ = run(sol, f"{n} {k - k1}\n{a}\n")
    assert out == b, f"sol({k - k1}, sol({k1})) != sol(k)"
    done.append("split")
    return done


def cmd_build():
    sol = compile_cpp(SOLUTION, "solution")
    brute = compile_cpp(BRUTE, "brute")
    os.makedirs(DATA, exist_ok=True)
    tests = plan()

    def one(idx):
        pattern, n, k, seed = tests[idx]
        inp = make_input(pattern, n, k, seed)
        out, dt = run(sol, inp)
        checks = validate(inp, out, sol, brute, random.Random(idx))
        name = f"{idx + 1:02d}"
        with open(os.path.join(DATA, name + ".in"), "w") as f:
            f.write(inp)
        with open(os.path.join(DATA, name + ".out"), "w") as f:
            f.write(out + "\n")
        return f"{name}  n={n:<6} k={k:<10} {pattern:<12} {'+'.join(checks)}"

    failed = False
    with ThreadPoolExecutor(max(1, (os.cpu_count() or 2) // 2)) as ex:
        futs = [ex.submit(one, i) for i in range(len(tests))]
        for i, fut in enumerate(futs):
            try:
                print(fut.result(), flush=True)
            except Exception as e:
                failed = True
                print(f"{i + 1:02d}  FAILED {tests[i]}: {e}", flush=True)
    print("FAILED" if failed else f"wrote {len(tests)} tests to {os.path.relpath(DATA, ROOT)}/")
    return 1 if failed else 0


def cmd_check(src):
    exe = compile_cpp(os.path.abspath(src), "check_" + os.path.splitext(os.path.basename(src))[0])
    names = sorted(f[:-3] for f in os.listdir(DATA) if f.endswith(".in"))
    bad, worst = 0, 0.0
    for name in names:
        with open(os.path.join(DATA, name + ".in")) as f:
            inp = f.read()
        with open(os.path.join(DATA, name + ".out")) as f:
            exp = f.read().strip()
        n, k, _ = parse(inp)
        try:
            out, dt = run(exe, inp)
            verdict = "OK" if out == exp else "WA"
        except Exception as e:
            dt, verdict = 0.0, f"RE ({e})"
        if verdict == "OK" and dt > TIME_LIMIT:
            verdict = "TLE"
        worst = max(worst, dt)
        bad += verdict != "OK"
        print(f"{name}  n={n:<6} k={k:<10} {dt:6.3f}s  {verdict}", flush=True)
    print(f"{len(names) - bad}/{len(names)} passed, max time {worst:.3f}s")
    return 1 if bad else 0


def cmd_stress(iters):
    sol = compile_cpp(SOLUTION, "solution")
    brute = compile_cpp(BRUTE, "brute")
    rng = random.Random()
    patterns = ["random", "same:R", "two:WG", "alt:GR", "one_off", "periodic:2", "periodic:3"]
    for it in range(iters):
        if rng.random() < 0.5:
            n, k = rng.randint(1, 13), rng.randint(1, MAX_K)
        else:
            n = rng.randint(1, 3000)
            k = rng.randint(1, min(MAX_K, BRUTE_BUDGET // (100 * n)))
        inp = make_input(rng.choice(patterns), n, k, rng.randrange(10**9))
        got, _ = run(sol, inp)
        exp, _ = run(brute, inp)
        if got != exp:
            print(f"MISMATCH on iteration {it}:\n{inp}expected {exp}\ngot      {got}")
            return 1
        if (it + 1) % 100 == 0:
            print(f"{it + 1}/{iters} ok", flush=True)
    print(f"all {iters} random tests passed")
    return 0


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    cmd = argv[1]
    if cmd == "build":
        return cmd_build()
    if cmd == "check":
        return cmd_check(argv[2] if len(argv) > 2 else SOLUTION)
    if cmd == "stress":
        return cmd_stress(int(argv[2]) if len(argv) > 2 else 500)
    if cmd == "gen":
        pattern, n, k = argv[2], int(argv[3]), int(argv[4])
        sys.stdout.write(make_input(pattern, n, k, argv[5] if len(argv) > 5 else 0))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
