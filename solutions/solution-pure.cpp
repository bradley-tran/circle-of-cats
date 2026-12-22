#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using u32 = uint32_t;
using u64 = uint64_t;

// Colors W=0, R=1, G=2. When cats with colors a and b talk, both become
// -(a+b) mod 3 (this also covers a == b, since -2a == a mod 3), so every talk
// is linear over GF(3).
//
// Number the talks of the whole process consecutively: talk i of step t
// (cats i and i+1, 0-indexed, the last one wrapping to cat 0) produces s[t*n+i].
// In every talk the left cat holds the previous talk's result s[p-1], and the
// right cat holds the result of its own last talk, n-1 talks earlier. So from
// the second step on the process is the single recurrence
//     s[p] = -(s[p-1] + s[p-d]),   d = n-1,
// with characteristic polynomial P(x) = x^d + x^(d-1) + 1, and the state after
// step t is the window s[(t-1)n+1 .. tn].
//
// We need d consecutive terms around index k*n, so compute r = x^N mod P and
// combine the first 2d-1 terms with r in one convolution. Over GF(3),
// f(x)^3 = f(x^3), so exponentiating in base 3 needs no multiplications at all,
// only reductions mod the trinomial P, which are O(d).
// Total: O(n log k + n log n).

const u32 MOD = 998244353;

u64 pw(u64 b, u64 e)
{
    u64 r = 1;
    for (b %= MOD; e; e >>= 1, b = b * b % MOD)
        if (e & 1)
            r = r * b % MOD;
    return r;
}

void ntt(vector<u32> &a, bool inv)
{
    int n = a.size();
    for (int i = 1, j = 0; i < n; i++)
    {
        int b = n >> 1;
        for (; j & b; b >>= 1)
            j ^= b;
        j ^= b;
        if (i < j)
            swap(a[i], a[j]);
    }
    vector<u32> ws(max(1, n / 2));
    for (int l = 2; l <= n; l <<= 1)
    {
        u64 w = pw(3, (MOD - 1) / l);
        if (inv)
            w = pw(w, MOD - 2);
        int half = l >> 1;
        ws[0] = 1;
        for (int j = 1; j < half; j++)
            ws[j] = ws[j - 1] * w % MOD;
        for (int i = 0; i < n; i += l)
            for (int j = 0; j < half; j++)
            {
                u32 u = a[i + j], v = (u64)a[i + j + half] * ws[j] % MOD;
                a[i + j] = u + v >= MOD ? u + v - MOD : u + v;
                a[i + j + half] = u >= v ? u - v : u + MOD - v;
            }
    }
    if (inv)
    {
        u64 iv = pw(n, MOD - 2);
        for (auto &x : a)
            x = x * iv % MOD;
    }
}

inline int mix(int a, int b) { return (6 - a - b) % 3; }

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

int main()
{
    ios::sync_with_stdio(0);
    cin.tie(0);
    int n;
    ll k;
    string col;
    cin >> n >> k >> col;
    // A lone cat only talks to itself, which never changes anything.
    if (n == 1 || k == 0)
    {
        cout << col << "\n";
        return 0;
    }
    vector<int> v(n);
    for (int i = 0; i < n; i++)
        v[i] = col[i] == 'W' ? 0 : col[i] == 'R' ? 1 : 2;

    // Step 1 by hand: s[0..n-1].
    vector<int> s(n);
    s[0] = mix(v[0], v[1]);
    for (int i = 1; i + 1 < n; i++)
        s[i] = mix(s[i - 1], v[i + 1]);
    s[n - 1] = mix(s[n - 2], s[0]);

    // a[j] = s[j+1] obeys the recurrence from a[d] on; extend to 2d-1 terms.
    int d = n - 1;
    vector<u32> a(2 * d - 1);
    for (int j = 0; j < d; j++)
        a[j] = s[j + 1];
    for (int j = d; j < 2 * d - 1; j++)
        a[j] = mix(a[j - 1], a[j - d]);

    // Answer is a[N .. N+d-1] with N = (k-1)n. Compute r = x^N mod P by Horner
    // over the base-3 digits of N: r <- r(x^3) * x^digit mod P.
    ll N = (k - 1) * n;
    vector<int> digits;
    for (ll t = N; t > 0; t /= 3)
        digits.push_back(t % 3);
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

    // a[N+j] = sum_i r[i] * a[i+j]: middle product of reversed r with a.
    // Sums stay below 4d < MOD, so exact values survive the NTT.
    int L = 1;
    while (L < 2 * d - 1)
        L <<= 1;
    vector<u32> ra(L, 0);
    for (int i = 0; i < d; i++)
        ra[i] = r[d - 1 - i];
    a.resize(L, 0);
    ntt(a, 0);
    ntt(ra, 0);
    for (int i = 0; i < L; i++)
        a[i] = (u64)a[i] * ra[i] % MOD;
    ntt(a, 1);

    // State after step k: cats 1..n-1 are a[N..N+d-1]; cat 0 matches cat n-1.
    string out(n, ' ');
    for (int j = 0; j < d; j++)
        out[j + 1] = "WRG"[a[j + d - 1] % 3];
    out[0] = out[n - 1];
    cout << out << "\n";
}
