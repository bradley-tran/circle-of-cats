
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
const int MOD = 998244353, GMOD = 3;
ll pw(ll a, ll b, ll m)
{
    ll r = 1;
    a %= m;
    for (; b > 0; b >>= 1)
    {
        if (b & 1)
            r = r * a % m;
        a = a * a % m;
    }
    return r;
}
void ntt(vector<ll> &a, bool inv)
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
    // Precompute roots per level to avoid repeated pw() calls in the hot loop
    for (int l = 2; l <= n; l <<= 1)
    {
        ll w = inv ? pw(GMOD, MOD - 1 - (MOD - 1) / l, MOD) : pw(GMOD, (MOD - 1) / l, MOD);
        int half = l >> 1;
        // Build twiddle table for this level
        vector<ll> ws(half);
        ws[0] = 1;
        for (int j = 1; j < half; j++) ws[j] = ws[j-1] * w % MOD;
        for (int i = 0; i < n; i += l)
        {
            for (int j = 0; j < half; j++)
            {
                ll u = a[i + j], v = a[i + j + half] * ws[j] % MOD;
                a[i + j] = (u + v) % MOD;
                a[i + j + half] = (u - v + MOD) % MOD;
            }
        }
    }
    if (inv)
    {
        ll iv = pw(n, MOD - 2, MOD);
        for (auto &x : a)
            x = x * iv % MOD;
    }
}
typedef vector<int> poly;
void strip(poly &a)
{
    while (a.size() > 1 && !a.back())
        a.pop_back();
    if (a.empty())
        a = {0};
}
bool iszero(const poly &a) { return a.size() == 1 && a[0] == 0; }
pair<poly, poly> pdivmod(poly a, poly b)
{
    strip(a); strip(b);
    if (iszero(b)) { return {{0}, {0}}; }
    if ((int)a.size() < (int)b.size()) return {{0}, a};
    poly q(a.size() - b.size() + 1, 0);
    int inv_lead = (b.back() == 1) ? 1 : 2;
    for (int i = (int)a.size() - 1; i >= (int)b.size() - 1; i--)
    {
        int coeff = (a[i] * inv_lead) % 3;
        if (coeff == 0) continue;
        q[i - (int)b.size() + 1] = coeff;
        for (int j = 0; j < (int)b.size(); j++)
            a[i - (int)b.size() + 1 + j] = (a[i - (int)b.size() + 1 + j] - coeff * b[j] % 3 + 3) % 3;
    }
    strip(a); strip(q);
    return {q, a};
}
poly pgcd(poly a, poly b)
{
    strip(a); strip(b);
    while (!iszero(b)) {
        auto [q, r] = pdivmod(a, b);
        a = b; b = r;
    }
    if (!iszero(a) && a.back() != 1) {
        int inv = (a.back() == 1) ? 1 : 2;
        for (auto &x : a) x = x * inv % 3;
    }
    return a;
}
poly pmul3(const poly &a, const poly &b)
{
    if (iszero(a) || iszero(b)) return {0};
    int sc = a.size() + b.size() - 1;
    poly c(sc, 0);
    for (int i = 0; i < (int)a.size(); i++)
        for (int j = 0; j < (int)b.size(); j++)
            c[i+j] = (c[i+j] + a[i] * b[j]) % 3;
    strip(c);
    return c;
}
poly pmul(const poly &a, const poly &b)
{
    if (iszero(a) || iszero(b))
        return {0};
    int sa = a.size(), sb = b.size(), sc = sa + sb - 1, n = 1;
    while (n < sc)
        n <<= 1;
    vector<ll> fa(n), fb(n);
    for (int i = 0; i < sa; i++)
        fa[i] = a[i];
    for (int i = 0; i < sb; i++)
        fb[i] = b[i];
    ntt(fa, 0);
    ntt(fb, 0);
    for (int i = 0; i < n; i++)
        fa[i] = fa[i] * fb[i] % MOD;
    ntt(fa, 1);
    poly c(sc);
    for (int i = 0; i < sc; i++)
        c[i] = fa[i] % 3;
    strip(c);
    return c;
}
poly prev_p(const poly &a, int n)
{
    poly r(n, 0);
    for (int i = 0; i < min((int)a.size(), n); i++)
        r[i] = a[a.size() - 1 - i];
    return r;
}
poly plcm(poly a, poly b)
{
    strip(a); strip(b);
    if (iszero(a)) return b;
    if (iszero(b)) return a;
    poly g = pgcd(a, b);
    auto [q, r] = pdivmod(b, g);
    // Use NTT-based pmul (O(n log n)) instead of naive pmul3 (O(n^2))
    // for large polynomials that arise during minimal polynomial computation.
    poly result = ((int)a.size() + (int)q.size() > 64) ? pmul(a, q) : pmul3(a, q);
    strip(result);
    if (!iszero(result) && result.back() != 1) {
        int inv = 2; // in GF(3): inv(2) = 2
        for (auto &x : result) x = x * inv % 3;
    }
    return result;
}
poly pinv(const poly &f, int n)
{
    if (n <= 0)
        return {0};
    poly h = {(f[0] == 1) ? 1 : 2};
    for (int m = 1; m < n; m <<= 1)
    {
        int len = min(2 * m, n);
        poly ft(f.begin(), f.begin() + min((int)f.size(), len));
        poly fh = pmul(ft, h);
        poly t(len, 0);
        for (int i = 0; i < len; i++)
        {
            int v = (i < (int)fh.size()) ? fh[i] : 0;
            t[i] = ((i == 0 ? 2 : 0) - v % 3 + 6) % 3;
        }
        h = pmul(h, t);
        h.resize(len);
        for (auto &x : h)
            x = ((x % 3) + 3) % 3;
        strip(h);
        while ((int)h.size() < len)
            h.push_back(0);
    }
    h.resize(n);
    strip(h);
    return h;
}
struct FastMod
{
    poly m;
    int d;
    poly rmi;
    FastMod() {}
    FastMod(const poly &mod) : m(mod), d(mod.size() - 1)
    {
        poly rm = prev_p(m, d + 1);
        rmi = pinv(rm, d + 1);
    }
    poly operator()(const poly &a) const
    {
        if ((int)a.size() - 1 < d)
        {
            poly r = a;
            for (auto &x : r)
                x = ((x % 3) + 3) % 3;
            return r;
        }
        int da = a.size() - 1, qlen = da - d + 1;
        poly ra = prev_p(a, qlen), q = pmul(ra, rmi);
        q.resize(qlen);
        for (auto &x : q)
            x = ((x % 3) + 3) % 3;
        reverse(q.begin(), q.end());
        strip(q);
        poly qm = pmul(q, m);
        poly r(d);
        for (int i = 0; i < d; i++)
        {
            int va = (i < (int)a.size()) ? a[i] : 0, vqm = (i < (int)qm.size()) ? qm[i] : 0;
            r[i] = ((va - vqm) % 3 + 3) % 3;
        }
        strip(r);
        return r;
    }
};
static const uint8_t TBL[3][3] = {{0, 2, 1}, {2, 1, 0}, {1, 0, 2}};

#include <random>

int main()
{
    ios::sync_with_stdio(0);
    cin.tie(0);
    int n;
    ll k;
    cin >> n >> k;
    string col;
    cin >> col;
    vector<uint8_t> st(n);
    for (int i = 0; i < n; i++)
        st[i] = (col[i] == 'W') ? 0 : (col[i] == 'R') ? 1
                                                      : 2;
    if (k == 0)
    {
        cout << col << "\n";
        return 0;
    }
    
    static const uint8_t ADD_MOD3[7] = {1, 2, 0, 1, 2, 0, 1};
    
    auto step = [&](vector<uint8_t> &v)
    {
        if (n == 1) {
            // Single cat talks to itself: same color → no change
            return;
        }
        // c0 = what cat[0] becomes (from talking to cat[1]);
        // saved before mutation so wrap-around is correct.
        uint8_t c0 = TBL[v[0]][v[1]];
        uint8_t c = c0;
        int i = 1;
        while (i + 16 < n) {
            // Compute the independent terms to advance c by 16 elements
            // since 16 is even, c_new = c_old + sum(v_odd - v_even)
            int diff = 0;
            diff += v[i+1] - v[i+2];
            diff += v[i+3] - v[i+4];
            diff += v[i+5] - v[i+6];
            diff += v[i+7] - v[i+8];
            diff += v[i+9] - v[i+10];
            diff += v[i+11] - v[i+12];
            diff += v[i+13] - v[i+14];
            diff += v[i+15] - v[i+16];
            
            int c_next = ((int)c + diff) % 3;
            if (c_next < 0) c_next += 3;
            
            // Now fill the array, we can do it normally since cpu can pipeline this
            // Because c_next is known, the next block can start IMMEDIATELY!
            // To completely eliminate the loop-carried dependency of 'lc':
            // lc_k = (c + SUM_{j=0}^{k-1} (v_{odd} - v_{even}))
            uint8_t p = c;
            for (int k = 0; k < 16; k += 2) {
                uint8_t x = v[i + k + 1];
                uint8_t y = v[i + k + 2];
                v[i + k] = TBL[p][x];
                p = ADD_MOD3[p + x - y + 2];
                v[i + k + 1] = p;
            }
            c = (uint8_t)c_next;
            i += 16;
        }
        // Epilogue: handle remaining elements (always < 16)
        for (; i < n; i++) {
            if (i < n - 1) {
                c = TBL[c][v[i + 1]];
                v[i] = c;
            } else {
                c = TBL[c][c0];
                v[n - 1] = v[0] = c;
            }
        }
    };

    struct BM3
    {
        vector<int> seq, C, B;
        int L = 0, m = 1, b = 1;
        BM3() { C = {1}; B = {1}; }
        void feed(int s)
        {
            seq.push_back(s);
            int i = seq.size() - 1;
            long long d_ll = seq[i];
            int c_sz = C.size();
            for (int j = 1; j < c_sz; j++) {
                d_ll += (long long)C[j] * seq[i - j];
                if ((j & 15) == 0) d_ll %= 3; // Keep within LL range
            }
            int d = d_ll % 3;
            if (d == 0) { m++; return; }
            if (2 * L <= i)
            {
                auto T = C;
                int co = (b == 1) ? d : 2 * d % 3;
                if (C.size() < B.size() + m) C.resize(B.size() + m, 0);
                for (int j = 0; j < (int)B.size(); j++)
                    C[j + m] = (C[j + m] - co * B[j] % 3 + 3) % 3;
                L = i + 1 - L;
                B = T;
                b = d;
                m = 1;
            }
            else
            {
                int co = (b == 1) ? d : 2 * d % 3;
                if (C.size() < B.size() + m) C.resize(B.size() + m, 0);
                for (int j = 0; j < (int)B.size(); j++)
                    C[j + m] = (C[j + m] - co * B[j] % 3 + 3) % 3;
                m++;
            }
        }
        poly get_poly()
        {
            if (L == 0) return {1};
            poly p(L + 1);
            for (int j = 0; j <= L; j++) p[j] = (C[L - j] % 3 + 3) % 3;
            return p;
        }
    };

    // Over GF(3), random projections often land in invariant subspaces,
    // giving minimal polynomials that are too small. Instead, we find the
    // minimal polynomial of v w.r.t. M by running BM on a set of coordinates
    // and taking their LCM. Using the first few coordinates virtually
    // guarantees finding the full minimal polynomial.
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

    int L = mp.size() - 1;
    if (L <= 0)
    {
        for (int i = 0; i < n; i++) cout << (st[i] == 0 ? 'W' : st[i] == 1 ? 'R' : 'G');
        cout << "\n";
        return 0;
    }

    // Fast polynomial exponentiation
    FastMod fmod(mp);
    poly rem = {1}, base = {0, 1};
    ll kk = k;
    while (kk > 0)
    {
        if (kk & 1) rem = fmod(pmul(rem, base));
        base = fmod(pmul(base, base));
        kk >>= 1;
    }

    // Optimized reconstruction using Baby-step Giant-step (O(N * sqrt(L)))
    int B = sqrt(rem.size()) + 1;
    vector<vector<uint8_t>> baby_steps(B);
    {
        vector<uint8_t> bv = st;
        for (int j = 0; j < B; j++) {
            baby_steps[j] = bv;
            if (j < B - 1) step(bv);
        }
    }
    
    int num_blocks = (rem.size() + B - 1) / B;
    vector<uint8_t> res_v(n, 0);
    // Evaluation from highest block downwards (Horner's method)
    for (int g = num_blocks - 1; g >= 0; g--) {
        // Apply M^B to res_v (Giant step)
        if (g < num_blocks - 1) {
            for (int s = 0; s < B; s++) step(res_v);
        }
        
        // Add current block: sum_{b < B} rem[g*B + b] * M^b * st
        vector<int> block_sum(n, 0);
        for (int b = 0; b < B && g * B + b < (int)rem.size(); b++) {
            int coeff = rem[g * B + b];
            if (coeff == 0) continue;
            for (int l = 0; l < n; l++) {
                block_sum[l] += coeff * baby_steps[b][l];
            }
        }
        for (int l = 0; l < n; l++) res_v[l] = (res_v[l] + block_sum[l]) % 3;
    }

    const char rc[] = {'W', 'R', 'G'};
    for (int i = 0; i < n; i++) cout << rc[res_v[i]];
}
