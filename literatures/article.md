# Pushing my favorite obscure problem to new limits with SIMD (tentative)

Ever since I retired from competitive programming - that is, more than 10 years ago, there are some problems that still linger in my head.
Today let's visit one such problem "Magical colorful cats", (hereon referred to as CATS)

## The problem

In competitive programming, the hardest problems usually have very simple text. CATS is no doubt one such problem. The text reads:

There is a circle of n cats, including white cats, red cats, and green cats.
When two cats of different colors talk with each other, they both change to third color. If they have the same color, nothing happens.

On each step, the 1st cat talks with the 2nd cat, the 2nd cat talks with the 3rd cat,… and the nth cat talks with the 1st cat.

Given the original color of n cats, your task is to find the color of n cats after k steps.

## The history

The problem itself is interesting, but what makes me adored it is how it comes to me. The problem setter (the person who write the problem text & create test cases) is a friend of mine. He is by his own admission could only solve the original one that has a "gentle" ceiling of $n \le 10000$ and $k \le 30000$.

But he is someone who can see the potential of a problem and he created the version with $n \le 20000$, then another one with $n \le 50000$ & $k \le 10^9$. By then it could no longer be solved using ad-hoc methods and forced the competitor to exercise their mathematic prowess, which they did, much to his delight.

But his delight lies not on the fact that they solved it, but that there were so many approaches have been tried.

## Krylov/Berlekamp–Massey

Write the colors as W = 0, R = 1, G = 2. When cats with colors $a$ and $b$ talk, both become $-(a + b) \bmod 3$. That formula also covers two cats of the same color, because $-2a \equiv a \pmod 3$. So every talk is linear over $\mathbb{F}_3$, one step is a fixed $n \times n$ matrix $M$, and the answer is $M^k v$ for the starting vector $v$.

That alone doesn't get far. Multiplying two $n \times n$ matrices costs about $n^3 \approx 10^{14}$ operations at $n = 50\,000$, and simulating all $10^9$ steps is $nk = 5 \cdot 10^{13}$ talks.

But we never need $M$ itself, only what it does to one vector. The vectors $v, Mv, M^2 v, \dots$ live in an $n$-dimensional space, so at most $n$ of them are linearly independent. Their span is the Krylov subspace, and there is a monic polynomial $p$ of degree $L \le n$ with $p(M)\,v = 0$. Take the smallest such $p$, the minimal polynomial of $v$. Dividing $x^k$ by it gives
$$x^k = q(x)\,p(x) + r(x) \quad\Longrightarrow\quad M^k v = q(M)\,p(M)\,v + r(M)\,v = r(M)\,v.$$

The remainder $r = x^k \bmod p$ takes $O(\log k)$ polynomial products modulo $p$. Turning it back into a state, $r(M)\,v$, is a separate reconstruction step. I'll come back to it, because it's far from cheap. But first we need $p$.

#### Finding $p$ with Berlekamp–Massey

Berlekamp–Massey (BM) takes a sequence of numbers and returns the shortest linear recurrence that generates it. If that recurrence has length $L$, then $2L$ terms are enough, and BM runs in $O(L^2)$. We have a sequence of vectors, not numbers, so we project it: pick a vector $u$ and set $a_t = u \cdot M^t v$. Any such sequence obeys $p$, because
$$\sum_i p_i\, a_{t+i} = u \cdot M^t\, p(M)\, v = 0.$$

The Krylov solution uses the simplest projections there are: single cats ($u = e_i$), that is, the color of cat $i$ over time. It follows the first 20 cats at once. One pass simulates $2n + 10$ steps and feeds each cat's color to its own incremental BM, so no state is ever stored:

```cpp
int klen = 2 * n + 10;
int num_coords = min(n, 20);

// Run all coordinate BMs in parallel during a single Krylov pass
vector<BM3> bms(num_coords);
{
    vector<uint8_t> cv = st;
    for (int t = 0; t < klen; t++) {
        for (int c = 0; c < num_coords; c++)
            bms[c].feed(cv[c]);
        if (t < klen - 1) step(cv);
    }
}

poly mp = {1};
for (int c = 0; c < num_coords; c++)
    mp = plcm(mp, bms[c].get_poly());
```

Each `feed` is one BM iteration. It checks how far the current recurrence is from predicting the new term, which costs $O(L)$, and if the prediction is wrong it patches the recurrence, which costs $O(L)$ again. The patch divides by an earlier discrepancy, and over $\mathbb{F}_3$ that division is free, because 1 and 2 are each their own inverse. `get_poly` turns the recurrence $C$ into $p$ by reversing it: $p(x) = x^L + C_1 x^{L-1} + \dots + C_L$.

#### Why 20 cats

One sequence isn't enough. BM returns the minimal polynomial of the numbers $a_t$. That divides $p$, but it's a proper divisor whenever $u$ is blind to part of the Krylov subspace. For each irreducible factor of $p$ of degree $d$, a random $u$ misses it with probability $3^{-d}$: 1/3 for $x + 1$ or $x - 1$, 1/9 for a quadratic factor. Over a large field that probability would be negligible, and Wiedemann's algorithm relies on exactly that. Over $\mathbb{F}_3$ it happens all the time.

In a quick experiment on random inputs with $n$ from 20 to 101, one random projection recovered all of $p$ only 53–70% of the time. Single cats do better, but they still miss: cat 0 alone fell short on 16 of 140 random inputs ($n$ from 21 to 150). The first 20 cats together never did. Their results are combined with an LCM, $\text{lcm}(a, b) = ab / \gcd(a, b)$, with the GCD from Euclid's algorithm over $\mathbb{F}_3$. The solution never checks $p(M)\,v = 0$ afterwards, so 20 cats is a safety margin, not a guarantee.

#### The costly reconstruction

With $p$ in hand, $r = x^k \bmod p$ comes from square-and-multiply, where each reduction multiplies by a precomputed inverse of $p$ (Newton iteration and NTT). What's left is turning $r$ back into a state: $r(M)\,v = \sum_j r_j M^j v$. That sum has about $n$ terms, and each term is a state the solution didn't keep.

The solution uses baby-step giant-step. It stores the first $B = \lfloor\sqrt{L}\rfloor + 1$ states $v, Mv, \dots, M^{B-1}v$, then works through $r$ in blocks of $B$ coefficients from the top:
$$w \leftarrow M^B w + \sum_{b < B} r_{gB+b}\, M^b v.$$

The code comment calls this $O(n\sqrt{L})$, but that assumes $M^B$ costs about as much as $M$. It doesn't. The only way to apply $M^B$ is $B$ single steps, so the giant steps add up to about $L$ steps, the same number plain Horner needs. On top of that, every nonzero coefficient of $r$ (about two thirds of them) costs a vector addition of length $n$. So the reconstruction is still $O(nL)$. At $n = 50\,000$ that's about $n^2 = 2.5 \cdot 10^9$ talks plus $1.7 \cdot 10^9$ additions. Baby-step giant-step pays off when you evaluate a polynomial at a matrix and matrix products are the expensive part. Applied to a single vector, it can't beat Horner, which already takes one step per coefficient.

#### What it costs

On test 21 ($n = 50\,000$, $k = 10^9$), compiled with `-O2` on the same laptop:

| phase | time |
|---|---|
| Krylov pass: simulating $2n + 10$ steps | 4.8 s |
| Krylov pass: feeding the 20 BMs | 102 s |
| LCM of the 20 polynomials | 0.14 s |
| $x^k \bmod p$ | 1.0 s |
| reconstruction | 2.8 s (2.4 s of it in the giant steps) |
| total | 112 s |

It got TLE on the $n \le 50\,000$ version, and on this laptop it takes almost two minutes.

Almost all of that time goes into discovering $p$: 20 BMs at $O(n^2)$ each, plus the simulation that feeds them. The exponentiation, the only part that depends on $k$, takes a second. But any polynomial that annihilates $v$ works in the division above, even one of higher degree. Cayley–Hamilton gives one that works for every $v$: the characteristic polynomial of $M$. Its degree is $n$, and $p$ usually comes out only a few degrees lower (here $L = 49\,999$). If we could write the characteristic polynomial down directly, the Krylov pass, the BMs and the LCM would all disappear. That's what the first accepted solution did.

It kept the reconstruction, though, and with the BMs gone the reconstruction is most of what's left: 2.45 s of its 3.2 s at $n = 50\,000$.


## The first accepted solution

The Krylov solution spends almost two minutes finding a polynomial that it could, in principle, have written down before the first talk. This solution writes it down. The characteristic polynomial of $M$ turns out to have a closed form, and the key to it is an identity about Fibonacci numbers from 1680.

### One step in slow motion

Keep $v$ for the colors before a step and $w = Mv$ for the colors after it, and let $c_i$ be the color both cats leave talk $i$ with. Talk $i$ is between cat $i$ and cat $i + 1$. The left cat comes straight from the previous talk, and the right cat hasn't talked yet in this step:
$$c_0 = -(v_0 + v_1), \qquad c_i = -(c_{i-1} + v_{i+1}) \quad (1 \le i \le n - 2), \qquad c_{n-1} = -(c_{n-2} + c_0).$$
Afterwards cat $i$ holds $c_i$ for $1 \le i \le n - 1$, and cat 0 holds $c_{n-1}$, the same color as cat $n - 1$.

$v_0$ and $v_1$ only ever appear as a sum, so columns 0 and 1 of $M$ are equal and $M$ is singular. Every other eigenvalue takes more work.

### Eigenvectors follow a Fibonacci recurrence

Suppose $Mv = \lambda v$ with $\lambda \ne 0$. Over $\mathbb{F}_3$, $\lambda$ may live in an extension field, the way a real matrix can have complex eigenvalues, but none of the algebra below cares. Now $v_i = w_i / \lambda = c_i / \lambda$ for every $i \ge 1$. Put $v_{i+1} = c_{i+1} / \lambda$ into talk $i$ and solve for $c_{i+1}$:
$$c_{i+1} = -\lambda\,(c_i + c_{i-1}), \qquad 1 \le i \le n - 2.$$

Each talk's color is determined by the two before it, so $c_0$ and $c_1$ fix the rest. That's a Fibonacci recurrence with an extra factor of $-\lambda$. Define the polynomials $F_k(\lambda)$ by
$$F_0 = 0, \qquad F_1 = 1, \qquad F_{k+1} = -\lambda\,(F_k + F_{k-1}).$$
At $\lambda = -1$ these are the Fibonacci numbers themselves: $0, 1, 1, 2, 3, 5, 8, \dots$

In matrix form, one talk is
$$\begin{pmatrix} c_{k+1} \\ c_k \end{pmatrix} = Q \begin{pmatrix} c_k \\ c_{k-1} \end{pmatrix}, \qquad Q = \begin{pmatrix} -\lambda & -\lambda \\ 1 & 0 \end{pmatrix}, \qquad Q^k = \begin{pmatrix} F_{k+1} & -\lambda F_k \\ F_k & -\lambda F_{k-1} \end{pmatrix}.$$
At $\lambda = -1$, $Q$ is the Fibonacci Q-matrix $\left(\begin{smallmatrix} 1 & 1 \\ 1 & 0 \end{smallmatrix}\right)$.

### Closing the circle

Two talks aren't covered yet: the first one, where cat 0 still holds its starting color, and the last one, where the circle closes. The first talk says $c_0 = -(v_0 + v_1)$, with $v_0 = c_{n-1} / \lambda$ and $v_1 = c_1 / \lambda$. The last talk says $c_{n-1} + c_{n-2} = -c_0$.

Both conditions read better if the recurrence runs two talks past the end of the circle. The last talk gives $c_n = -\lambda\,(c_{n-1} + c_{n-2}) = \lambda c_0$, and with that the first gives $c_{n+1} = -\lambda\,(c_n + c_{n-1}) = \lambda c_1$. So after $n$ talks the recurrence has come back to where it started, scaled by $\lambda$:
$$Q^n \begin{pmatrix} c_1 \\ c_0 \end{pmatrix} = \lambda \begin{pmatrix} c_1 \\ c_0 \end{pmatrix}.$$

That has a nonzero solution exactly when $\lambda$ is an eigenvalue of the $2 \times 2$ matrix $Q^n$:
$$\det(Q^n - \lambda I) = \lambda^2 - \lambda \mathop{\mathrm{tr}}(Q^n) + \det(Q^n) = 0.$$
An $n \times n$ question has turned into a $2 \times 2$ one.

### Cassini's identity

The trace is linear in the $F_k$: $\mathop{\mathrm{tr}}(Q^n) = F_{n+1} - \lambda F_{n-1}$. The determinant, expanded from the entries, is quadratic: $-\lambda\,(F_{n+1} F_{n-1} - F_n^2)$. But a determinant is multiplicative, so $\det(Q^n) = (\det Q)^n = \lambda^n$, and comparing the two gives
$$F_{n+1} F_{n-1} - F_n^2 = -\lambda^{n-1}.$$

At $\lambda = -1$ this is Cassini's identity, $F_{n+1} F_{n-1} - F_n^2 = (-1)^n$, and the proof above is the standard one with the Q-matrix. It gets rid of the quadratic terms. The solution's comments phrase the boundary conditions as a $2 \times 2$ system in $c_0$ and $c_1$ and expand its determinant, and the same identity cancels the same products there.

What's left is linear in the $F_k$. Replace $F_{n+1}$ with $-\lambda\,(F_n + F_{n-1})$ and divide by $\lambda^2$:
$$F_n + 2F_{n-1} + \lambda^{n-2} + 1 = 0.$$
$F_k$ has degree $k - 1$ and leading coefficient $(-1)^{k-1}$, so $F_n$ dominates. Multiplying by $(-1)^{n-1}$ makes the polynomial monic of degree $n - 1$:
$$P_n(\lambda) = (-1)^{n-1} \left( F_n(\lambda) + 2F_{n-1}(\lambda) + \lambda^{n-2} + 1 \right).$$

### From eigenvalues to the characteristic polynomial

The argument finds the nonzero eigenvalues but says nothing about their multiplicities. The solution relies on something stronger,
$$\det(\lambda I - M) = \lambda\, P_n(\lambda),$$
and I checked that against the characteristic polynomial of $M$, computed directly, for every $n$ from 3 to 40.

Cayley–Hamilton then gives $P_n(M)\,M = 0$. So $P_n$ annihilates every state that has already taken one step, $P_n(M)\,(Mv) = 0$. That's why the solution simulates the first step by hand and then only needs $x^{k-1} \bmod P_n$. The zero eigenvalue is simple, too: $F_k(0) = 0$ for $k \ge 2$, so $P_n(0) = \pm 1$ for $n \ge 3$, and one step is all it takes to get rid of it.

### Writing $P_n$ down

The $F_k$ have a closed form. Their generating function is
$$\sum_k F_k t^k = \frac{t}{1 + \lambda(t + t^2)} = \sum_{j \ge 0} (-1)^j \lambda^j\, t^{j+1} (1 + t)^j,$$
and reading off the coefficient of $t^k$ gives
$$F_k(\lambda) = \sum_{j = \lceil (k-1)/2 \rceil}^{k-1} (-1)^j \binom{j}{k - 1 - j} \lambda^j.$$

The binomials are only needed mod 3, and Lucas's theorem computes those one base-3 digit at a time: $\binom{a}{b} \equiv \prod_i \binom{a_i}{b_i} \pmod 3$. The only digit pairs that matter are $\binom{2}{1} = 2$, and any $b_i > a_i$, which makes the whole product 0:

```cpp
inline int binom_mod3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int ans = 1;
    while (n > 0 || k > 0) {
        int ni = n % 3;
        int ki = k % 3;
        if (ki > ni) return 0;
        if (ni == 2 && ki == 1) ans = (ans * 2) % 3;
        n /= 3;
        k /= 3;
    }
    return ans;
}
```

Then $P_n$ is one pass for $F_n$, one for $2F_{n-1}$, and two more terms, all in $O(n \log n)$:

```cpp
// Add F_n(lambda)
for (int j = (n - 1) / 2; j < n; j++) {
    int m = n - 1 - j;
    int b = binom_mod3(j, m);
    if (b) {
        int sign = (j % 2 == 0) ? 1 : 2;
        p[j] = (p[j] + sign * b) % 3;
    }
}
```

At $n = 50\,000$ that takes 0.5 ms, against the Krylov solution's 107 s for the simulation, the BMs and the LCM.

Lucas's theorem also says most of those binomials are 0. Pascal's triangle mod 3 is a Sierpiński-style fractal, mostly empty, and at $n = 50\,000$ only 1 152 of the 50 000 coefficients of $P_n$ are nonzero. That's still too many to reduce by one term at a time, though. A reduction would cost about $1\,152 \cdot 50\,000 \approx 6 \cdot 10^7$ operations, and binary powering needs around 50 of them. So the solution reduces with the standard NTT method: a Newton iteration computes the inverse of the reversed $P_n$ once, and each reduction multiplies by it to get the quotient $q$, then subtracts $q P_n$.

### The reconstruction, tuned

The reconstruction is the Krylov solution's baby-step giant-step, and it's still $O(nL)$. Two details make it cheaper.

The step function, which the two solutions share, breaks the chain of talks. Two talks in a row are $c_{i+1} = -(c_i + v_{i+2})$ and $c_{i+2} = -(c_{i+1} + v_{i+3})$, and the two minus signs cancel:
$$c_{i+2} = c_i + v_{i+2} - v_{i+3}.$$
So the carry into the next block of 16 cats comes from a sum of differences of the old colors, without waiting for the 16 talks in between:

```cpp
int diff = 0;
diff += (int)v[i+1] - (int)v[i+2];
diff += (int)v[i+3] - (int)v[i+4];
// ... six more pairs ...
diff += (int)v[i+15] - (int)v[i+16];

int c_next = ((int)c + diff) % 3;
```

The talks inside the block still run one after another, but the next block doesn't wait for them. This halves the giant steps: 2.13 s with the skip, 4.07 s without it. The same sign trick comes back much later, in the AVX2 version of the pure solution.

The block sums avoid multiplications. The coefficients of $x^{k-1} \bmod P_n$ are 1 or 2, so each baby step goes into one of two accumulators, and they're combined once per block:

```cpp
if (coeff == 1) {
    #pragma GCC ivdep
    for (int l = 0; l < n; l++) sum1[l] += bs[l];
} else {
    #pragma GCC ivdep
    for (int l = 0; l < n; l++) sum2[l] += bs[l];
}
```

The accumulators are `uint16_t`. A block has $B = 224$ baby steps with colors up to 2, so a sum never gets past 448. Even at plain `-O2`, GCC vectorizes both loops with 128-bit SSE2 registers, eight sums per instruction. The baby steps also sit in one contiguous buffer instead of 224 separate vectors. With these changes the block sums take 0.12 s. The Krylov version takes about 0.4 s for the same work.

None of this touches the giant steps. They're one step per coefficient of the remainder, and they're 2.13 s of the 2.25 s the reconstruction takes.

### What it costs

On test 21 ($n = 50\,000$, $k = 10^9$), compiled with `-O2` on the same laptop. The total is the median of 5 runs, and the phases come from an instrumented copy:

| phase | time |
|---|---|
| first step, and $P_n$ from Lucas's theorem | 0.5 ms |
| Newton inverse of the reversed $P_n$ | 0.05 s |
| $x^{k-1} \bmod P_n$, binary powering | 0.64 s |
| reconstruction: 224 baby steps | 0.01 s |
| reconstruction: block sums | 0.12 s |
| reconstruction: giant steps | 2.13 s |
| total | 2.96 s |

It was accepted under the online judge's lax limits. Next to the Krylov solution's 112 s, finding the polynomial went from 107 s to half a millisecond. What's left is the $n^2$ reconstruction, now three quarters of the run and growing faster with $n$ than anything else.

## The optimizations

### Polynomial-ring exponentiation

The first accepted solution still spends most of its time rebuilding the state. $x^{k-1} \bmod P_n$ only says how to combine the states the circle passes through, and assembling that combination costs one step per coefficient. It would be better to work in a ring whose elements *are* states, so that whatever the exponentiation returns is already the answer. For this problem such a ring exists, and the step itself points to it.

#### Running a step backwards

Write $w$ for the colors before a step and $w'$ for the colors after it. Take a cat $i$ in the middle of the circle. By the time it talks to cat $i + 1$, it has already talked to cat $i - 1$ and holds $w'_{i-1}$, while cat $i + 1$ still holds $w_{i+1}$. Both leave with the third color:
$$w'_i = -(w'_{i-1} + w_{i+1}).$$

Each new color depends on the new color before it, so a step is a chain that runs all the way around the circle. Solve for the old color instead:
$$w_{i+1} = -w'_i - w'_{i-1}.$$

Now there's no chain: every old color is a fixed combination of two neighbouring new colors. Write a state as a polynomial $\sum_i w_i z^i$, and that's multiplication by $t = -z - z^2$. The $z$ term moves $w'_i$ up to position $i + 1$, and the $z^2$ term moves $w'_{i-1}$ there. So running a step backwards is a multiplication, and running it forwards is division by $t$. Dividing by $t$ one coefficient at a time is exactly the chain above.

#### Closing the circle

That covers the middle of the circle. The ends are where it gets fiddly. Cat 0 talks twice, first with cat 1 and last with cat $n - 1$, and that last talk gives cat $n - 1$ and cat 0 the same color. So after the first step $w_0 = w_{n-1}$, and only $n - 1$ colors are free. Set $d = n - 1$ and encode a state as
$$e(w) = -w_0 + w_1 z + w_2 z^2 + \dots + w_{d-1} z^{d-1}$$
in the ring $R = \mathbb{F}_3[z] / (z^d + z + 1)$. Then, for every state $w$ that has already taken one step,
$$e(w) = t \cdot e(w').$$

For $z^3$ up to $z^{d-1}$, this is the recurrence above. The product $t \cdot e(w')$ also spills two terms past the top, at $z^d$ and $z^{d+1}$, and folding them back with $z^d = -z - 1$ lands them on $z^0$, $z^1$ and $z^2$. Those are exactly the positions the wrap-around mixes up. Take the constant term. The fold makes it $w'_{n-2} + w'_{n-3}$, and cat $n - 2$'s talk with cat $n - 1$ says $w'_{n-2} = -(w'_{n-3} + w_{n-1})$, so that's $-w_{n-1} = -w_0$. This is where the minus sign in the encoding comes from: $z^d = -1 - z$ sends position $d$, where cat $n - 1$ would sit, back to position 0 with a minus sign. The $z$ and $z^2$ coefficients take a little more algebra but work out the same way. I also checked the identity against direct simulation for every $n$ from 4 to 59.

The encoding needs $n \ge 4$. With three cats or fewer, every state is fixed after one step (an exhaustive check confirms it), so the solution stops there.

#### A step is multiplication by $t^{-1}$

$t$ is a unit in $R$. $z \cdot (z^{d-1} + 1) = z^d + z = -1$, so $z$ is invertible, and so is $1 + z = -z^d$. Hence $t = -z(1 + z)$ has an inverse, and
$$e(w') = t^{-1} \cdot e(w).$$

Stepping forward is multiplication by $t^{-1}$, so $k$ steps come down to one exponentiation:

1. Simulate the first step, so that $w_0 = w_{n-1}$.
2. Encode the state and multiply it by $t^{-(k-1)}$.
3. Decode: negate the constant coefficient and give it to cats 0 and $n - 1$.

$t^{-1}$ has a simple closed form. For even $d$ its coefficients are $1, 2, 1, 2, \dots, 1, 0$, and for odd $d$ they're $0, 2, 1, 2, \dots, 1, 2, 2$. You don't need to derive it, though. $t^{-1} = t^{-1} \cdot 1$ is just one step applied to the state that encodes 1: cats 0 and $n - 1$ green, everyone else white.

Encoding and decoding are a couple of lines each:

```cpp
// After one sweep color[0] == color[n-1]. Encode the independent
// coordinates as -color[0] + sum_{i=1}^{n-2} color[i] z^i.
vector<int> encoded(color.begin(), color.end() - 1);
encoded[0] = (3 - encoded[0]) % 3;

// ... encoded = t^(-(k-1)) * encoded ...

color[0] = (3 - encoded[0]) % 3;
for (int i = 1; i < degree; ++i) color[i] = encoded[i];
color[n - 1] = color[0];
```

A multiplication in $R$ is an ordinary NTT product followed by a fold. The NTT runs modulo 998244353, but the inputs are 0, 1 and 2, so every coefficient of the integer product is at most $4(n - 1)$, far below the modulus even at $n = 10^6$. The NTT therefore returns the exact integer product, and a `% 3` finishes it. Reducing modulo the trinomial is then one pass from the top down: the coefficient at each position $i \ge d$ is subtracted from positions $i - d$ and $i - d + 1$.

#### What it saves

Both solutions compute in a ring where one element stands for $M$: $x$ in $\mathbb{F}_3[x]/(P_n)$, and $t^{-1}$ in $R$. (Cassini's $P_n$ does vanish at $t^{-1}$ in $R$, as it should. I checked up to $n = 59$.) The difference is how an element turns back into a state. From $\mathbb{F}_3[x]/(P_n)$, that's the $O(nL)$ reconstruction. From $R$, it's one negation. Concretely:

- **No reconstruction.** The result of the exponentiation is the encoded answer.
- **Cheaper products.** Reducing modulo a trinomial is a single $O(n)$ pass. The first accepted solution reduces modulo a dense $P_n$, which needs a Newton inverse up front and two more products for every reduction. That's 7 transforms per step, against 3 here, or 2 for a squaring, which skips the second forward transform.

On test 21 ($n = 50\,000$, $k = 10^9$), compiled with `-O2` on the same laptop, median of 5 runs. To keep base 3 out of it for now, the ring version here uses plain binary square-and-multiply:

| | exponentiation | reconstruction | total |
|---|---|---|---|
| first accepted solution | 0.71 s | 2.26 s | 2.97 s |
| polynomial ring, binary powering | 0.41 s | none | 0.41 s |

Both walk the same 30 bits of $k - 1$, about 30 squarings and 21 multiplications, with transforms of the same length, $2^{17}$. The two NTT implementations differ, though, so the exponentiation times don't track the transform counts exactly.

With the reconstruction gone, the whole solution is $O(n \log n \log k)$. At $n = 500\,000$ and $k = 10^9$ the same binary version takes 4.0 s. The first accepted solution can't even run there as written (its NTT tables stop at $2^{18}$), and its reconstruction grows with $n^2$, so it would need roughly 100 times its 2.3 s.

At that size, binary powering does 121 transforms of length $2^{20}$. The next trick cuts that number using something special about characteristic 3: cubing is almost free. The final version of this solution uses it and runs the same input in 1.3 s.

### Base-3 exponentiation and cheap Frobenius cubes

Binary square-and-multiply spends most of its transforms on squarings. The loop squares the base at every bit, whether the bit is 0 or 1, and adds a multiplication only at the 1 bits. For $k - 1 = 999\,999\,999$, 30 bits with 21 ones, that's 29 squarings at 2 transforms each and 21 multiplications at 3 each: $58 + 63 = 121$. The squarings are the part you can't skip. In characteristic 3, though, there's a power that costs nothing.

#### Cubing is free

Expand a cube:
$$(a + b)^3 = a^3 + 3a^2 b + 3ab^2 + b^3.$$
Over $\mathbb{F}_3$ the two middle terms are multiples of 3, so they vanish and $(a + b)^3 = a^3 + b^3$. The same goes for any number of terms. Each coefficient also survives cubing unchanged, because $0^3 = 0$, $1^3 = 1$ and $2^3 = 8 \equiv 2$. Put together:
$$\Big(\sum_i c_i z^i\Big)^3 = \sum_i c_i z^{3i}.$$

This is the Frobenius map. Cubing a polynomial over $\mathbb{F}_3$ doesn't multiply anything: coefficient $i$ just moves to position $3i$. Reducing modulo $z^d + z + 1$ respects sums and products, so the identity holds in $R$ too, as long as the result is reduced afterwards. It has degree up to $3d - 3$, and the same top-down pass that reduces products handles it in $O(n)$:

```cpp
vector<int> cube(const vector<int>& a) const {
    // Frobenius in characteristic three:
    // (sum a_i z^i)^3 = sum a_i z^(3i).
    vector<int> result(3 * degree_ - 2, 0);
    for (int i = 0; i < degree_; ++i) result[3 * i] = a[i];
    return reduce(move(result));
}
```

There's no transform at all. At $n = 500\,000$ a cube takes 2.2 ms, against 67 ms for a squaring and 107 ms for a multiplication (best of 5 runs each).

#### Powering in base 3

So cube instead of squaring. Write the exponent in base 3, $k - 1 = \sum_j e_j 3^j$ with digits $e_j \in \{0, 1, 2\}$. Then
$$t^{-(k-1)} = \prod_j \big(t^{-3^j}\big)^{e_j}.$$

Each factor $t^{-3^j}$ is the cube of the one before it, so moving up to the next digit costs nothing. A digit 0 costs nothing either. A digit 1 is one multiplication (3 transforms), and a digit 2 squares the factor first and then multiplies (2 + 3 = 5 transforms). It's the same right-to-left loop as binary, with the squaring of the base replaced by a cube:

```cpp
// Apply t^(-(k-1)). Base three makes each base update a cheap
// Frobenius cube; only nonzero ternary digits require NTT products.
int64 exponent = k - 1;
vector<int> base = move(inverse_t);
while (exponent > 0) {
    const int digit = exponent % 3;
    if (digit == 1) {
        encoded = ring.multiply(encoded, base);
    } else if (digit == 2) {
        const vector<int> base_squared = ring.square(base);
        encoded = ring.multiply(encoded, base_squared);
    }
    exponent /= 3;
    if (exponent > 0) base = ring.cube(base);
}
```

Binary pays for every bit. Base 3 pays only for the nonzero digits. That only works because the cube is free. In most rings a cube costs a squaring and a multiplication, and base 3 would lose to binary.

#### What the digits cost

$999\,999\,999$ in base 3 is `2120200200021010000`: 19 digits, only 8 of them nonzero, and 5 of those are 2s. That's $3 \cdot 3 + 5 \cdot 5 = 34$ transforms, against 121 for binary.

It's a lucky exponent, though. $999\,999\,999 = 3^4 \cdot 12\,345\,679$, so it ends in four zeros. In a typical exponent the digits 0, 1 and 2 come up about equally often, so a digit costs $(0 + 3 + 5)/3 = 8/3$ transforms on average. A digit carries $\log_2 3 \approx 1.58$ bits, so that's about 1.7 transforms per bit of exponent. Binary pays 3.5: a squaring for every bit and a multiplication for half of them. Over 200 000 random $k$ up to $10^9$, binary averaged 100 transforms and base 3 averaged 50.

Since the digit string decides everything, the spread is wide. On the $n = 500\,000$ tests, compiled with `-O2` on the same laptop, median of 5 runs:

| test | $k$ | $k - 1$ in base 3 | transforms, binary | transforms, base 3 | binary | base 3 |
|---|---|---|---|---|---|---|
| 30 | 387 420 490 | `1000000000000000000` | 98 | 3 | 3.22 s | 0.20 s |
| 26 | 1 000 000 000 | `2120200200021010000` | 121 | 34 | 4.06 s | 1.29 s |
| 27 | 999 999 999 | `2120200200021002222` | 118 | 51 | 3.94 s | 1.75 s |
| 35 | 123 456 789 | `22121022020212122` | 97 | 62 | 3.22 s | 2.21 s |
| 29 | 387 420 489 | `222222222222222222` | 95 | 90 | 3.09 s | 3.04 s |

Test 30 is as good as it gets: $k - 1 = 3^{18}$, so the whole exponentiation is 18 cubes and one multiplication. Test 29 is one lower, eighteen 2s in a row, and there base 3 saves almost nothing. On the smaller test 21 ($n = 50\,000$, $k = 10^9$) the time goes from 0.41 s to 0.12 s.

The worst exponent up to $10^9$ is a 1 followed by eighteen 2s, $k - 1 = 2 \cdot 3^{18} - 1$. It needs 93 transforms, only 7 fewer than binary needs for the same number. I'll come back to that one when $n$ goes up to $10^6$.

Every transform that's left goes into multiplying by some $t^{-3^j}$, and those polynomials are not sparse enough to exploit.
The cube only moves coefficients around, whatever it's applied to. If the element being raised to a power were a monomial, multiplying by it would be a shift, and the exponentiation wouldn't need a single transform. That's where the next solution starts.

## The best "pure software" solution

The base-3 section ended on a wish: if the element being raised to a power were a monomial, the exponentiation wouldn't need any transforms. This solution gets there by changing the unit of time. The ring solution moves forward one step at a time, and a step is the dense element $t^{-1}$. Here time moves forward one talk at a time, and a talk turns out to be multiplication by $x$. The powering does no multiplications at all, and the whole run needs exactly three transforms, for one convolution at the very end.

### One talk at a time

Number every talk in the whole process in order. The $i$-th talk of step $t$ (both counted from 0) is talk $p = tn + i$, and $s_p$ is the color both cats leave it with.

Now look at who shows up to talk $p$. The left cat comes straight from the previous talk, so it holds $s_{p-1}$. The right cat last talked with its own right neighbour, one lap earlier, and that was exactly $n - 1$ talks ago. The wrap-around follows the same rule. In the last talk of a step, cat 0 is the right cat, and its previous talk was the first talk of the same step, $n - 1$ talks earlier. In the first talk of the next step, cat 0 comes straight from that wrap-around talk. So with $d = n - 1$ again,
$$s_p = -(s_{p-1} + s_{p-d}).$$

The circle is gone. The whole process is one linear recurrence of order $d$ over $\mathbb{F}_3$. Only the first step breaks the pattern, because there the cats haven't talked yet and still hold their starting colors. The solution simulates that step directly, and from its last talk on the recurrence holds.

The answer is easy to find in the sequence, too. Every cat holds the result of its latest talk. After $k$ steps the last talk is number $kn - 1$, between cat $n - 1$ and cat 0. Cat $i \ge 1$ last talked in talk $(k-1)n + i$. So the state is $d$ consecutive terms, $s_{kn-d}$ up to $s_{kn-1}$, and cat 0 copies cat $n - 1$. That's the same $w_0 = w_{n-1}$ the ring solution's encoding relied on.

Nothing here needs $n \ge 4$, unlike the ring encoding. The only special case is a single cat, which only ever talks to itself and never changes.

So the problem comes down to $d$ consecutive terms of a linear recurrence, about $kn \approx 10^{15}$ terms in.

### Jumping $10^{15}$ talks ahead

The code drops $s_0$ and renumbers, $a_j = s_{j+1}$. The first step then supplies $a_0, \dots, a_{d-1}$, every later term follows the recurrence, and the answer is $a_N, \dots, a_{N+d-1}$ with $N = (k-1)n$.

The characteristic polynomial of the recurrence is
$$P(x) = x^d + x^{d-1} + 1,$$
a trinomial again. From here it's the Krylov argument from the beginning of the post, with a shift in place of $M$. Let $S$ shift a sequence by one place, $(Sa)_j = a_{j+1}$. The recurrence says $P(S)\,a = 0$, so dividing $x^N$ by $P$ gives
$$x^N = q(x)\,P(x) + r(x) \quad\Longrightarrow\quad S^N a = r(S)\,a, \quad\text{that is,}\quad a_{N+j} = \sum_{i < d} r_i\, a_{i+j}.$$

This time nothing has to be discovered. $P$ is known before the first talk, and reducing modulo a trinomial is a single $O(n)$ pass.

### Powering a monomial

That leaves $r = x^N \bmod P$, and $x$ is a monomial. The previous section walked through the base-3 digits of the exponent from the bottom, cubing the base as it went. Here the multiplier never changes, so it's simpler to go from the top, Horner style. For each digit, starting with the most significant one:
$$r \leftarrow r^3 \cdot x^{\text{digit}} \bmod P.$$

Both parts are free. The cube is the Frobenius map again, which moves coefficient $j$ to position $3j$. Multiplying by $x^{\text{digit}}$ moves it $0$, $1$ or $2$ places further. So one scatter does both, and a reduction modulo $P$, from the top down with $x^j = -x^{j-1} - x^{j-d}$, finishes the digit:

```cpp
// Reduce f modulo P(x) = x^d + x^(d-1) + 1 over GF(3): x^j == -x^(j-1) - x^(j-d).
void reduce(vector<int> &f, int d)
{
    for (int j = (int)f.size() - 1; j >= d; j--)
    {
        int c = f[j];
        if (!c)
            continue;
        f[j - 1] = (f[j - 1] + 3 - c) % 3;
        f[j - d] = (f[j - d] + 3 - c) % 3;
    }
    f.resize(d);
}

// ...

vector<int> r(d, 0), f;
r[0] = 1;
for (int i = (int)digits.size() - 1; i >= 0; i--)
{
    f.assign(3 * d, 0);
    for (int j = 0; j < d; j++)
        f[3 * j + digits[i]] = r[j];
    reduce(f, d);
    swap(r, f);
}
```

There isn't a single multiplication in that loop. $N < 10^{15} < 3^{32}$, so it has at most 32 ternary digits, and each digit costs a scatter into $3d$ slots and up to $2d$ folds. That's $O(n \log(nk))$ for the whole power. A digit costs the same whether it's 0, 1 or 2, so the digit string that decided everything in the previous section no longer matters.

### Reading off the answer

What's left is $a_{N+j} = \sum_i r_i\, a_{i+j}$ for $j = 0, \dots, d - 1$. That's $d$ sums of $d$ terms each, and done directly it's the $O(n^2)$ reconstruction all over again. But it's a correlation. Reverse $r$, multiply it by $a_0, \dots, a_{2d-2}$, and coefficient $d - 1 + j$ of the product is exactly $a_{N+j}$. The first step supplies $d$ of those terms, and the recurrence supplies the other $d - 1$, which is about one more step of simulation.

The full product has $3d - 2$ coefficients, but only the middle $d$ are needed. A cyclic transform of length $L$ folds coefficient $L + m$ onto coefficient $m$, and with $L \ge 2d - 1$ everything that folds over lands below position $d - 1$, where nothing is read. So the transforms are no longer than the ring solution's: $2^{20}$ at $n = 500\,000$, $2^{21}$ at $n = 10^6$. As before, the inputs are 0, 1 and 2 and every sum stays below $4d$, far below the modulus, so a `% 3` at the end gives the exact answer.

That's one convolution, two forward transforms and one inverse. It's the only place the solution multiplies polynomials, and it needs the same three transforms whatever $k$ is.

### The monomial was there all along

Looking back, the ring solution was one change of variable away from all this. In $R$, $1 + z = -z^d$, so
$$t = -z(1 + z) = z^{d+1} = z^n.$$
One step, $t^{-1}$, is $z^{-n}$, and the ring solution was computing $t^{-(k-1)} = z^{-N}$ with the same $N = (k-1)n$ as here. The catch is that $z^{-1} = -(1 + z^{d-1})$ isn't a monomial in $z$. Write $x = z^{-1}$, though, and multiply $z^d + z + 1 = 0$ by $x^d$: that's $1 + x^{d-1} + x^d = 0$, which is $P$. So $R$ and $\mathbb{F}_3[x]/(P)$ are the same ring in different variables, and the step that looked dense is $x^n$: $n$ talks, each one a shift.

### What it costs

On the $n = 500\,000$ tests from the base-3 table, compiled with `-O2` on the same laptop, median of 5 runs:

| test | $k$ | transforms, ring | ring, base 3 | this solution |
|---|---|---|---|---|
| 30 | 387 420 490 | 3 | 0.20 s | 0.21 s |
| 26 | 1 000 000 000 | 34 | 1.29 s | 0.21 s |
| 27 | 999 999 999 | 51 | 1.75 s | 0.21 s |
| 35 | 123 456 789 | 62 | 2.21 s | 0.20 s |
| 29 | 387 420 489 | 90 | 3.04 s | 0.20 s |

Test 30 was the ring solution's best case: $k - 1 = 3^{18}$, 18 free cubes and one multiplication. There the two tie. This solution runs at that speed on every input. On test 21 ($n = 50\,000$, $k = 10^9$) it takes 0.02 s, against 0.12 s.

The NTT here is a plain textbook one, with a bit-reversal pass, twiddles recomputed for every level and a `%` for every multiplication. At $2^{21}$ it costs about 80 ms per transform, roughly what the scalar ring solution pays. The whole speed-up comes from the count: 3 transforms instead of up to 93.

At $n = 10^6$ the time splits like this. This is test 49, the ring solution's worst case ($k = 774\,840\,978$), though for this solution any $k$ with 32 digits costs about the same:

| phase | time |
|---|---|
| first step, plus $d - 1$ more terms | 0.01 s |
| $x^N \bmod P$, 32 digits | 0.18 s |
| one convolution, 3 transforms of length $2^{21}$ | 0.25 s |
| total | 0.45 s |

The part without a single multiplication now takes 40% of the run. Each digit folds up to 2 million coefficients one at a time, with a branch and two `% 3` per fold. Every fold also writes the coefficient the next one reads, so the loop is one long dependency chain. That's still 0.45 s at $n = 10^6$, with no hardware-specific tricks at all.

## SIMD - when hardware joins the talk

Hardware-based optimizations are no stranger to competitive programming, but 10 years ago they were mostly about writing architecture-specific assembly. Those optimizations usually have little to do with the actual problem, so they were frowned upon in some circles, but I digress.

Today, SIMD is mature enough, and for this problem, it is not disconnected-from-problem like assembly - we're doing polynomial operations on a finite field.

To rule out the polynomial ring solution, I raised the limit to $n \le 10^6$. Sure enough, it could not pass as is. Can SIMD save it?

### Optimizing the polynomial ring solution with AVX2 based NTT & Montgomery

The polynomial-ring solution is correct, but at $n = 10^6$ it is nowhere near fast enough, and nearly all of its time goes into NTT products. The worst case in my test set is $k = 774\,840\,978$. Then $k - 1 = 2 \cdot 3^{18} - 1$, which in base 3 is a 1 followed by eighteen 2s: the worst possible digit string for base-3 exponentiation. Every 2 costs a squaring and a multiplication (5 transforms), and the leading 1 costs one multiplication (3 transforms), so the run needs 93 transforms. The products have degree up to $2d - 2 \approx 2 \cdot 10^6$, so every transform has length $2^{21}$.

A straightforward scalar NTT takes 8.4 s on this input, about 90 ms per transform once the bookkeeping around it is counted. Getting under 1 s means under 10 ms per transform, a 9× speed-up, with no help from the algorithm. So I left the math alone and rewrote the arithmetic with AVX2.

#### Eight Montgomery multiplications at once

998244353 is below $2^{30}$, so a residue fits in a 32-bit lane and a 256-bit register holds eight of them. Additions are easy. Multiplication is the problem: `a * b % MOD` needs a 64-bit product and a division, and AVX2 has neither vector division nor an instruction that returns the high half of a 32×32-bit product. What it does have is `_mm256_mul_epu32` (`vpmuludq`), which multiplies the even lanes into four full 64-bit products.

That is enough for Montgomery multiplication with $R = 2^{32}$. Take $q = (ab \bmod 2^{32}) \cdot \text{MOD}^{-1} \bmod 2^{32}$. Then $q \cdot \text{MOD} \equiv ab \pmod{2^{32}}$, so $ab - q \cdot \text{MOD}$ is divisible by $2^{32}$, and
$$\frac{ab - q\,\text{MOD}}{2^{32}} = \left\lfloor \frac{ab}{2^{32}} \right\rfloor - \left\lfloor \frac{q\,\text{MOD}}{2^{32}} \right\rfloor \equiv ab\,R^{-1} \pmod{\text{MOD}}.$$
The low halves cancel exactly, so only the high halves are needed. Do the even lanes, shift the odd lanes down and do them too, then blend the high halves back together. That's six `vpmuludq` for eight products:

```cpp
// a * b / R, in (0, 2 MOD). Requires a * b < R * MOD per lane.
inline __m256i mont_mul(__m256i a, __m256i b) {
    const __m256i mod = _mm256_set1_epi32(MOD);
    const __m256i mod_inv = _mm256_set1_epi32(MOD_INV);
    const __m256i prod_even = _mm256_mul_epu32(a, b);
    const __m256i prod_odd = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), _mm256_srli_epi64(b, 32));
    const __m256i qm_even = _mm256_mul_epu32(_mm256_mul_epu32(prod_even, mod_inv), mod);
    const __m256i qm_odd = _mm256_mul_epu32(_mm256_mul_epu32(prod_odd, mod_inv), mod);
    const __m256i prod_high = _mm256_blend_epi32(_mm256_srli_epi64(prod_even, 32), prod_odd, 0xAA);
    const __m256i qm_high = _mm256_blend_epi32(_mm256_srli_epi64(qm_even, 32), qm_odd, 0xAA);
    return _mm256_add_epi32(_mm256_sub_epi32(prod_high, qm_high), mod);
}
```

Two details keep this cheap:

- **Montgomery form only where it's free.** Twiddles are stored as $\omega R \bmod \text{MOD}$, so `mont_mul(x, ωR)` is just $x\omega$. The $R$ cancels, and the data itself never has to be converted into or out of Montgomery form: the inputs go in as plain 0, 1, 2 and the outputs come back as plain integers.
- **Lazy reduction.** Everything is kept in $[0, 2\,\text{MOD})$ instead of $[0, \text{MOD})$. Because $4\,\text{MOD} < 2^{32}$, one unreduced addition still fits in a lane, and `mont_mul` accepts any 32-bit operand as long as the other one is a twiddle below MOD. So the difference $u - v$ that goes into a multiplication is never reduced at all. Each remaining reduction is a single subtraction and a `min`:

```cpp
inline __m256i add(__m256i a, __m256i b) {  // [0, 2 MOD) + [0, 2 MOD) -> [0, 2 MOD)
    const __m256i sum = _mm256_add_epi32(a, b);
    return _mm256_min_epu32(sum, _mm256_sub_epi32(sum, _mm256_set1_epi32(2 * MOD)));
}
```

If `sum` is below $2\,\text{MOD}$, the subtraction wraps around to a huge unsigned number and `min` keeps `sum`. Otherwise it keeps `sum - 2 MOD`. There are no compares and no branches.

#### No bit reversal

A textbook NTT starts by permuting the array into bit-reversed order: millions of scattered swaps over 8 MB, which is cache-hostile and doesn't vectorize. But a convolution never looks at the spectrum in natural order:

- the forward transform is decimation in frequency, which takes natural order in and leaves bit-reversed order out;
- the pointwise product doesn't care about order;
- the inverse transform is decimation in time, which takes bit-reversed order in and gives natural order out.

The two permutations cancel, so neither is ever performed.

Natural-order twiddles (level `len` multiplies by $\omega_{2\,\text{len}}^j$, where $j$ is the position inside the block) bring a bonus. The last three levels use the same twiddles in every block: $\omega_8^0, \dots, \omega_8^3$ for len 4, $\{1, \omega_4\}$ for len 2, and just 1 for len 1. They become three constant registers, and the last level needs no multiplication at all.

#### The last three levels happen inside a register

For len ≥ 8, the two halves of a butterfly are two whole vectors, and the loop is just loads, a butterfly, and stores. For len 4, 2 and 1 the partners sit in the same register. I take two registers `x` and `y` (16 values) and shuffle all the "left" partners into one register `u` and all the "right" partners into `v`, so all eight multiplier lanes do useful work:

- len 4: `_mm256_permute2x128_si256` swaps 128-bit halves, so `u = [x0..x3 | y0..y3]` and `v = [x4..x7 | y4..y7]`.
- len 2: `_mm256_unpacklo_epi64` / `_mm256_unpackhi_epi64` give `u = [x0 x1 y0 y1 | x4 x5 y4 y5]` and `v = [x2 x3 y2 y3 | x6 x7 y6 y7]`.
- len 1: the twiddle is 1, so `_mm256_shuffle_epi32` swaps neighbours, and one addition, one subtraction and a `_mm256_blend_epi32` finish it.

After each butterfly the same shuffle puts the lanes back, so all three levels happen in one pass over memory. The inverse transform runs the same steps in the opposite order.

#### Fewer passes over memory

A transform of length $2^{21}$ is 8 MB of `uint32_t`, far more than the 512 KB L2 cache per core on this laptop's Ryzen 7 5700U. Two things keep the memory traffic down:

- **Radix-4.** Each pass loads four vectors, does two levels of butterflies, and stores four vectors, which halves the number of sweeps.
- **Depth-first blocking.** Above $2^{15}$ elements the transform recurses: one radix-4 pass over the whole array, then each quarter is finished before the next one is touched. Once a sub-transform has at most $2^{15}$ elements (128 KB), all of its remaining levels run back to back while it's still in cache.

One honest measurement: sweeping the block size from $2^{12}$ to $2^{17}$ only moved the worst case between 0.870 s and 0.890 s. On this machine the transform is limited by arithmetic, not memory.

#### Dividing by n for free

The inverse transform leaves every value multiplied by $n$. Instead of a separate pass to divide by $n$, I fold it into the pointwise product. Two `mont_mul`s divide by $R^2$, so multiplying by the constant $R^2 / n \bmod \text{MOD}$ leaves exactly $F_a F_b / n$:

```cpp
store(a + i, mont_mul(mont_mul(load(a + i), load(b + i)), scale));  // scale = R^2 / n
```

#### Don't forget the other O(n) work

Once the transforms were about 10× faster, the mod-3 bookkeeping around them started to show. The scalar version reduced modulo $z^d + z + 1$ by walking down the array with a branch and a `% 3` at every step, because a fold can create a new high term that also needs folding.

A product of two ring elements has degree at most $2d - 2$, so folding with $z^{d+j} = -z^{j+1} - z^j$ always lands below $d$. Each output coefficient is then a plain formula, $c_j - c_{d+j} - c_{d+j-1}$. That's a single branch-free loop, which also turns the lazy $[0, 2\,\text{MOD})$ values back into exact integers.

The Frobenius cube has degree up to $3d - 3$, so one fold isn't enough. Two passes do it: first the top third onto the middle, then the middle onto the bottom. Neither pass writes into its own input range. The intermediate values stay below 51, and a single `% 3` at the end finishes the job.

#### Results

The whole test suite passes: 51 tests, plus 428 random cases checked against the reference solution. On the heavy cases:

| n | k | scalar | AVX2 | speed-up |
|---|---|---|---|---|
| 1 000 000 | 774 840 978 (worst case, 93 transforms) | 8.41 s | 0.88 s | 9.5× |
| 999 999 | 478 132 119 | 5.68 s | 0.63 s | 9.0× |
| 1 000 000 | 1 000 000 000 | 3.36 s | 0.39 s | 8.7× |
| 524 289 | 387 420 489 | 3.17 s | 0.42 s | 7.5× |
| 500 000 | 123 456 789 | 2.08 s | 0.31 s | 6.8× |

So yes, the polynomial-ring solution gets under 1 s, but only just. Five runs of the worst case took 0.87–0.88 s. That's a 12% margin on a laptop CPU, and a slower judge could still push it over.

The worst case now averages about 9.5 ms per transform, down from about 90 ms. The time splits as follows:

- NTT kernels: 78%
- pointwise products: 5.5%
- product reductions: 3.3%
- cubes and I/O: about 6%

One practical note: the code turns AVX2 on with `#pragma GCC target("avx2")`, because the test harness compiles with plain `-O2`. On a machine without AVX2 it crashes with an illegal instruction instead of falling back.

#### What's left

With arithmetic as the bottleneck, the next win is doing fewer transforms rather than faster ones. The right-to-left base-3 loop cubes the base at every step, so the base keeps changing and its transform has to be recomputed each time.

Processing the digits from the top instead, with $P \leftarrow P^3 \cdot X^{\text{digit}}$ and $X = t^{-1}$, keeps the multiplier fixed:

- the cube is still a free Frobenius map;
- the transforms of $X$ and $X^2$ are computed once;
- every nonzero digit then costs 2 transforms instead of 3 or 5.

For the worst case that's about 42 transforms instead of 93. I haven't tried it yet.

### Optimizing the polynomial reduction-only solution with bit-sliced trits

The reduction-only solution doesn't need SIMD to pass: it takes 0.45 s at $n = 10^6$. So this is about how far it can go, and its two halves need different tools. The convolution is three NTTs, and the AVX2 transform from the ring solution carries over almost unchanged. The powering is the opposite case. There isn't a single multiplication in it, only additions mod 3, up to two million folds per digit, and Montgomery arithmetic has nothing to offer there. It needs a different kind of vector.

#### Two bits per trit

A coefficient in $\mathbb{F}_3$, a trit, takes two bits. Stored side by side, those bits make arithmetic awkward, because a sum carries out of its 2-bit field. Bit-slicing stores them apart. A polynomial becomes two bit arrays, `lo` and `hi`: bit $i$ of `lo` is set when coefficient $i$ is 1, and bit $i$ of `hi` when it's 2. A 64-bit word then holds 64 coefficients and an AVX2 register holds 256, and arithmetic is plain logic, the same at every bit position.

Negating a whole polynomial is free. It swaps 1 and 2, so it swaps the two arrays, and the code just passes them the other way around. Addition takes six logic operations:

```cpp
inline Vec add(Vec x, Vec y) {
    const __m256i t = _mm256_xor_si256(_mm256_or_si256(x.lo, y.hi), _mm256_or_si256(x.hi, y.lo));
    return {_mm256_xor_si256(_mm256_or_si256(x.hi, y.hi), t), _mm256_xor_si256(_mm256_or_si256(x.lo, y.lo), t)};
}
```

That is,
$$t = (x_{\text{lo}} \lor y_{\text{hi}}) \oplus (x_{\text{hi}} \lor y_{\text{lo}}),
\qquad (x + y)_{\text{lo}} = (x_{\text{hi}} \lor y_{\text{hi}}) \oplus t,
\qquad (x + y)_{\text{hi}} = (x_{\text{lo}} \lor y_{\text{lo}}) \oplus t.$$

It's less arbitrary than it looks. $t$ is set exactly where the two trits differ, which the nine pairs quickly confirm. Where they're equal, $x + x = -x$: $t$ is 0, and the formula just swaps the arrays. Where they differ, the sum is minus the missing third value, the same rule the cats follow. It's 1 when neither trit is 2, and 2 when neither is 1. So either way the new `lo` is the OR of the two `hi` arrays and the new `hi` is the OR of the two `lo` arrays, each flipped where $t$ is set.

The same six operations work on a plain `u64`, 64 trits at a time, and the scalar parts of the solution use that version.

#### Turning the polynomial around

The pure solution's section ended on the problem. Every fold, $x^j = -x^{j-1} - x^{j-d}$, writes coefficient $j - 1$, the very next one to fold, so the next fold can't start until the current one is done, all the way down the array. Vectors only pay off when 256 coefficients can be computed at once. The chain comes from the $x^{d-1}$ term of $P$.

The way out is to turn the polynomial around. The convolution never used $r$ as it is, only reversed, $\bar r_i = r_{d-1-i}$, and as a polynomial that's $\bar r(z) = z^{d-1}\, r(1/z)$. "The monomial was there all along" showed that with $z = 1/x$, $\mathbb{F}_3[x]/(P)$ is the ring solution's $R = \mathbb{F}_3[z]/(z^d + z + 1)$. So in $R$
$$\bar r(z) = z^{d-1} \cdot z^{-N} = z^{-M}, \qquad M = N - (d - 1) = (k - 2)\,n + 2,$$
and since $\bar r$ has degree below $d$, that's already its reduced form. The solution can compute $\bar r$ directly and never see $r$. (That's for $k \ge 2$. With $k = 1$ the first step is the answer.)

In $R$ the top coefficient folds with $z^d = -1 - z$, so position $d + j$ lands on $j$ and $j + 1$, at least $d - 1$ places down. A fold never touches what the next fold is about to read, and the chain is gone.

The price is the base. $z^{-1}$ isn't a monomial in $z$, but it's close: $z^d + z + 1 = 0$ says $z\,(z^{d-1} + 1) = -1$, so
$$z^{-1} = -1 - z^{d-1}.$$
Multiplying by it moves every coefficient down one place, and the one that falls off the bottom comes back negated at positions $0$ and $d - 1$. So Horner works as before, digit by digit from the most significant,
$$\rho \leftarrow \rho(z^3) \cdot z^{-e},$$
and each digit is still a free cube and a shift, now with a patch at the ends.

#### A digit, 256 trits at a time

The cube spreads the coefficients three apart: $S = \rho(z^3)$ has $S_{3i} = \rho_i$, zeros in between, and degree up to $3d - 3$. Its top third folds twice, with $z^{2d} = (1 + z)^2 = 1 - z + z^2$, and its middle third once. For $1 \le m < d$ that gives
$$U_m = S_m - S_{d+m} - S_{d+m-1} + S_{2d+m} - S_{2d+m-1} + S_{2d+m-2}.$$

Every term reads $S$, and $S$ is zero off the multiples of 3. So at any position most of the six terms vanish, and which ones survive depends only on the position mod 3. For example, with $d = 3D$ and digit 0:
$$U_{3q} = \rho_q - \rho_{q+D} + \rho_{q+2D}, \qquad U_{3q+1} = -\rho_{q+D} - \rho_{q+2D}, \qquad U_{3q+2} = \rho_{q+2D}.$$

Each residue class of the result is a signed sum of one to three shifted copies of $\rho$ itself, $d/3$ coefficients long. The other values of $d \bmod 3$ and the shift by $z^{-e}$ only change which copies go into which class and how far they're shifted, so the code works out the six terms at the start of each digit. Then a digit is three steps:

1. For each class, add up its shifted copies of $\rho$, 256 trits at a time. Shifting by an arbitrary number of bits costs two unaligned loads, two shifts and an OR per array, and a negative copy just swaps `lo` and `hi`.
2. Interleave the three classes back into positions $3q$, $3q + 1$ and $3q + 2$.
3. Patch the ends. The formula needs $m \ge 1$, and $z^{-e}$ wraps $U_0$ and $U_1$ around to positions $0$, $d - 2$ and $d - 1$. Computing those two directly and fixing up at most three trits takes a handful of scalar operations. The patch needs $d \ge 3$, so three cats or fewer take the ring solution's shortcut: their state is fixed after one step.

The first two steps are the whole loop:

```cpp
for (int v = 0; v < vectors; ++v) {
    Vec y[3];
    for (int j = 0; j < 3; ++j) {
        for (int t = 0; t < count[j]; ++t) {
            const Term& term = terms[j][t];
            const Vec x = {funnel(term.lo + 4 * v, term.right, term.left),
                           funnel(term.hi + 4 * v, term.right, term.left)};
            y[j] = t == 0 ? x : add(y[j], x);
        }
    }
    interleave(y[0].lo, y[1].lo, y[2].lo, out.lo.data() + 12 * v);
    interleave(y[0].hi, y[1].hi, y[2].hi, out.hi.data() + 12 * v);
}
```

#### The interleave

About 70% of a digit's time goes into step 2, because every output bit comes from a different place. Inside a 64-bit lane, spreading 22 bits three places apart takes five shift-OR-mask steps, the same trick that builds Morton codes:

```cpp
// Moves bit i to bit 3i, for x < 2^22.
inline __m256i spread(__m256i x) {
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 32)), splat(0x003F00000000FFFF));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 16)), splat(0x003F0000FF0000FF));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 8)), splat(0x300F00F00F00F00F));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 4)), splat(0x30C30C30C30C30C3));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 2)), splat(0x9249249249249249));
    return x;
}
```

Bit $i$ has to move up $2i$ places. Each step handles one binary digit of that distance, 32 first and 2 last: OR-ing in a shifted copy puts every bit in two places, and the mask keeps the right one.

An output word holds 21 or 22 bits of each class. In every group of three words, the first starts with class 0, the second with class 1 (bit 64 is $3 \cdot 21 + 1$), and the third with class 2 (bit 128 is $3 \cdot 42 + 2$). So each output word is three spreads, shifted by 0, 1 and 2 places and ORed together. From 256 bits of each class the four lanes produce twelve words in the wrong order, and three permutes and six blends put them in place.

#### The rest of the run

The first step and the $d - 1$ extra terms are a chain too: $s_p = -(s_{p-1} + v_{p+1})$, and then $s_p = -(s_{p-1} + s_{p-d})$. But everything on the right except $s_{p-1}$ is already known, which makes it a prefix sum in disguise. With $y_p = (-1)^{p+1} s_p$ the first one becomes $y_p = y_{p-1} + (-1)^p\, v_{p+1}$, and the second works the same way with $s_{p-d}$ in place of $v_{p+1}$. So the code negates the odd positions of the input, takes prefix sums inside each 64-bit word with six shifted additions (by 1, 2, 4, 8, 16 and 32), adds the carry from the previous word, and negates the even positions back.

The convolution is the ring solution's transform with two changes. Both are about one-off costs, which 93 transforms used to spread out and 3 don't:

- **Building the twiddle table.** With a `%` per entry it took 6.7 ms, almost a whole transform. Now eight powers are computed directly, then $w^{m+j} = w^m w^j$ doubles the filled part with `mont_mul`, eight lanes at a time, and each lower level takes every other entry of the level above. That takes 1.1 ms, or 1.9 ms counting the page faults for the 8 MB table.
- **One table instead of two.** An inverse transform is a forward one with the root inverted. Run with the original root, it gives the right values in reverse order: position $i$ holds $n\,c_{-i \bmod n}$. So the inverse transform uses the forward twiddles, the answer is read backwards, and there's no second 8 MB table to build or page in.

Around the transform, trits go into the buffers as `u32`s (a byte shuffle and a compare turn 32 bits into 32 bytes, and `vpmovzxbd` widens them), and come out through a multiply-shift `% 3` and one more byte shuffle from 0, 1, 2 to `W`, `R`, `G`.

#### Results

The whole test suite passes: 51 tests, plus more than 4 000 random and boundary cases checked against the brute force and the scalar version. On the heavy cases from the ring solution's table, compiled with `-O2` on the same laptop, median of 5 runs:

| n | k | ring, AVX2 | pure | pure, AVX2 | speed-up |
|---|---|---|---|---|---|
| 1 000 000 | 774 840 978 | 0.886 s | 0.450 s | 0.037 s | 12.2× |
| 999 999 | 478 132 119 | 0.624 s | 0.462 s | 0.036 s | 12.7× |
| 1 000 000 | 1 000 000 000 | 0.381 s | 0.453 s | 0.036 s | 12.4× |
| 524 289 | 387 420 489 | 0.423 s | 0.206 s | 0.019 s | 11.0× |
| 500 000 | 123 456 789 | 0.303 s | 0.196 s | 0.018 s | 10.6× |

The speed-up column compares the two pure versions. On test 21 ($n = 50\,000$) it's 4 ms, against 21 ms.

The ring solution's worst case, the one that took 0.886 s with AVX2, takes this solution 0.037 s, 24 times less, and this solution takes about that long for every $k$.

At $n = 10^6$ the time splits like this (test 49, median of 7 runs):

| phase | scalar | AVX2 |
|---|---|---|
| first step, plus $d - 1$ more terms | 9.2 ms | 0.5 ms |
| $x^N \bmod P$ (as $z^{-M}$), 32 digits | 185 ms | 1.9 ms |
| convolution: twiddles, 3 transforms of length $2^{21}$, pointwise product | 244 ms | 25.1 ms |
| input, output and conversions | 2.8 ms | 6.1 ms |
| sum | 441 ms | 33.5 ms |

The powering is about 100 times faster: 58 µs per digit, against 5.8 ms. Only the conversions got slower. The scalar version keeps its coefficients as `int`s throughout, while this one packs and unpacks them. Packing into and out of the transform buffers takes 3.7 ms, and almost half of that is the kernel handing out fresh pages for 16 MB of buffers.

The same practical note as before applies: AVX2 is turned on with `#pragma GCC target("avx2")`, so on a machine without it the program crashes with an illegal instruction.

#### What's left

The three transforms now take 22 of the 33.5 ms, and they're the same 7.3 ms transforms as in the ring solution, so anything that makes them faster there makes this solution faster too. The powering has almost nothing left to give: even at zero cost, it would save 1.9 ms.

## Conclusion

Here is every solution in this post on two tests: test 21, at the limits of the $n \le 50\,000$ version ($n = 50\,000$, $k = 10^9$), and test 49, the $n = 10^6$ worst case I added for the SIMD section ($k = 774\,840\,978$). Same laptop, `-O2`, median of 5 runs:

| solution | test 21 | test 49 |
|---|---|---|
| Krylov/Berlekamp–Massey | 112 s | — |
| first accepted solution | 2.96 s | — |
| polynomial ring, base 3 | 0.12 s | 8.41 s |
| polynomial ring, base 3, AVX2 | 0.019 s | 0.886 s |
| pure | 0.021 s | 0.450 s |
| pure, AVX2 | 0.004 s | 0.037 s |

The first two are quadratic in $n$, so they don't get a time at $n = 10^6$.

From the first row to the last, test 21 got about 28 000 times faster. The math accounts for about 5 000 of that, and AVX2 for the last 5. Each solution got rid of a stage of the one before it. Cassini's identity replaced the Krylov pass and the BMs with half a millisecond of Lucas's theorem. The polynomial ring got rid of the reconstruction, base 3 got rid of the squarings, and counting talks instead of steps got rid of every multiplication but one convolution. Looking back, the solutions are less different than they seemed. Every one of them raises something that stands for a step, or a talk, to a huge power. Cassini's $P_n$ vanishes at $t^{-1}$, a step in $R$, and $R$ is $\mathbb{F}_3[x]/(P)$ in another variable, where a step is $x^n$. What changes is the ring the powering happens in, and what it costs to turn the result back into cats.

The other thing that kept coming back is the number 3. $-2a \equiv a$ is what makes a talk linear in the first place. 1 and 2 are their own inverses, so BM's division is free. Cubing is the Frobenius map, which makes 3 the right base and Horner's loop free. A trit fits in two bits, and negating a whole polynomial is a swap. It cuts the other way too: over a field this small, a single projection misses part of $p$ so often that the Krylov solution has to follow 20 cats. Almost every trick in this post is a fact about characteristic 3.

The SIMD section opened with a question: can AVX2 save the ring solution at $n = 10^6$? It can, just. It runs 9.5 times faster, and the worst case takes 0.886 s, 12% under the limit. But the pure solution, with no hardware tricks at all, was already twice as fast as that, and AVX2 made it 12 times faster too. On test 21 the AVX2 ring solution does edge out the scalar pure one, but there $k = 10^9$ is a lucky exponent that needs only 34 transforms. At $n = 10^6$ the order is back to what the math predicts. SIMD bought both solutions about an order of magnitude. It couldn't close the gap between 93 transforms and 3.

I also claimed at the start of that section that, unlike the assembly of ten years ago, SIMD here has something to do with the problem. The final solution has one part of each kind. The NTT is generic: Montgomery multiplication, no bit reversal, the last three levels inside a register. It would speed up any convolution modulo 998 244 353, and it's 22 of the final 33.5 ms. The powering is as specific to this problem as code gets. Bit-sliced, an addition in $\mathbb{F}_3$ is six logic operations, and with `lo` and `hi` swapped on the way out, it's exactly a talk between two cats. That part got about 100 times faster, from 185 ms to 1.9 ms, by far the biggest speed-up hardware gave anything in this post.

There's still room. The transforms are two thirds of what's left, so a faster NTT helps both AVX2 solutions. The ring solution also has its untried top-down loop, which should take its worst case from 93 transforms to about 42.

My friend's favorite part of this problem was never that people solved it, but how many different ways they tried. More than ten years on, revisiting the problem with the help of LLMs revealed just how much far we can push a deceptively simple riddle.
