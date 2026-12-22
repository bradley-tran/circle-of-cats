#include <bits/stdc++.h>
using namespace std;
using ll = long long;

/**
 * The alternative problem: the same cats, but in a line. Each step is the talks
 * (1,2), (2,3), ..., (n-1,n), without the nth cat talking with the 1st.
 *
 * One step is a lower Hessenberg matrix M (row i reaches column i + 1), with
 *     det(xI - M) = (-1)^(n-1) (x - 1) F_n(x),
 * a continuant of the tridiagonal pencil xB - S. After the first step the
 * state lies in Im(M), which chi(x) = det(xI - M) / x annihilates.
 *
 * Row 0 of M^j reaches exactly column j, so cat 0's colors a_0, a_1, ... are
 * triangular coordinates of the state:
 *     state (cats 0..n-2) == (1 - z) * A(t)  mod z^(n-1),  t = -z - z^2,
 * where A(y) = sum_j a_j y^j, and cat n-1 copies cat n-2.
 *
 *   1. one step, then a_0..a_{d-1} by un-composing with t (d = n - 1)
 *   2. extend a to 2d - 1 terms with the recurrence chi
 *   3. r = x^(k-1) mod chi, then a_{k-1+j} = sum_i r_i a_{i+j}
 *   4. compose with t, multiply by 1 - z
 * Composition with t splits in base 3 because t^3 = t(z^3): O(n log n), no NTT.
 */

const int MOD = 998244353, GMOD = 3;

ll pw(ll a, ll b) {
    ll r = 1;
    a %= MOD;
    for (; b > 0; b >>= 1) {
        if (b & 1) r = r * a % MOD;
        a = a * a % MOD;
    }
    return r;
}

const int MAX_NTT = 1 << 22; // products of length ~3n at n = 10^6
ll rt[MAX_NTT], irt[MAX_NTT];
int rev_bits[MAX_NTT];
int last_rev_n = -1;

void init_ntt() {
    static bool inited = false;
    if (inited) return;
    inited = true;
    ll w = pw(GMOD, (MOD - 1) / MAX_NTT);
    ll iw = pw(w, MOD - 2);
    rt[MAX_NTT / 2] = 1;
    irt[MAX_NTT / 2] = 1;
    for (int i = MAX_NTT / 2 + 1; i < MAX_NTT; i++) {
        rt[i] = rt[i - 1] * w % MOD;
        irt[i] = irt[i - 1] * iw % MOD;
    }
    for (int i = MAX_NTT / 2 - 1; i > 0; i--) {
        rt[i] = rt[i << 1];
        irt[i] = irt[i << 1];
    }
}

void ntt_fast(ll *a, int n, bool inv) {
    if (last_rev_n != n) {
        last_rev_n = n;
        for (int i = 1, j = 0; i < n; i++) {
            int b = n >> 1;
            for (; j & b; b >>= 1) j ^= b;
            j ^= b;
            rev_bits[i] = j;
        }
    }
    for (int i = 1; i < n; i++) {
        if (i < rev_bits[i]) swap(a[i], a[rev_bits[i]]);
    }
    for (int k = 1; k < n; k <<= 1) {
        for (int i = 0; i < n; i += (k << 1)) {
            for (int j = 0; j < k; j++) {
                ll z = a[i + j + k] * (inv ? irt[k + j] : rt[k + j]) % MOD;
                a[i + j + k] = a[i + j] - z < 0 ? a[i + j] - z + MOD : a[i + j] - z;
                a[i + j] = a[i + j] + z >= MOD ? a[i + j] + z - MOD : a[i + j] + z;
            }
        }
    }
    if (inv) {
        ll iv = pw(n, MOD - 2);
        for (int i = 0; i < n; i++) a[i] = a[i] * iv % MOD;
    }
}

typedef vector<int> poly;

void strip(poly &a) {
    while (a.size() > 1 && !a.back()) a.pop_back();
    if (a.empty()) a = {0};
}

bool iszero(const poly &a) { return a.size() == 1 && a[0] == 0; }

static ll fa_buf[MAX_NTT], fb_buf[MAX_NTT];

poly pmul_fast(const poly &a, const poly &b) {
    if (iszero(a) || iszero(b)) return {0};
    int sa = a.size(), sb = b.size(), sc = sa + sb - 1, n = 1;
    while (n < sc) n <<= 1;
    for (int i = 0; i < sa; i++) fa_buf[i] = a[i];
    for (int i = sa; i < n; i++) fa_buf[i] = 0;
    for (int i = 0; i < sb; i++) fb_buf[i] = b[i];
    for (int i = sb; i < n; i++) fb_buf[i] = 0;
    
    ntt_fast(fa_buf, n, 0);
    ntt_fast(fb_buf, n, 0);
    for (int i = 0; i < n; i++) fa_buf[i] = fa_buf[i] * fb_buf[i] % MOD;
    ntt_fast(fa_buf, n, 1);
    
    poly c(sc);
    for (int i = 0; i < sc; i++) c[i] = fa_buf[i] % 3;
    strip(c);
    return c;
}

poly prev_p(const poly &a, int n) {
    poly r(n, 0);
    for (int i = 0; i < min((int)a.size(), n); i++)
        r[i] = a[a.size() - 1 - i];
    return r;
}

poly pinv_fast(const poly &f, int n) {
    if (n <= 0) return {0};
    poly h = {(f[0] == 1) ? 1 : 2};
    for (int m = 1; m < n; m <<= 1) {
        int len = min(2 * m, n);
        poly ft(f.begin(), f.begin() + min((int)f.size(), len));
        poly fh = pmul_fast(ft, h);
        poly t(len, 0);
        for (int i = 0; i < len; i++) {
            int v = (i < (int)fh.size()) ? fh[i] : 0;
            t[i] = ((i == 0 ? 2 : 0) - v % 3 + 6) % 3;
        }
        h = pmul_fast(h, t);
        h.resize(len);
        for (auto &x : h) x = ((x % 3) + 3) % 3;
        strip(h);
        while ((int)h.size() < len) h.push_back(0);
    }
    h.resize(n);
    strip(h);
    return h;
}

struct FastMod {
    poly m;
    int d;
    poly rmi;
    int n_q, n_qm;
    vector<ll> rmi_ntt, m_ntt;

    FastMod() {}
    FastMod(const poly &mod) : m(mod), d(mod.size() - 1) {
        init_ntt();
        poly rm = prev_p(m, d + 1);
        rmi = pinv_fast(rm, d + 1);
        
        int da = 2 * d;
        int qlen = da - d + 1;
        
        n_q = 1;
        while (n_q < qlen + (int)rmi.size() - 1) n_q <<= 1;
        rmi_ntt.assign(n_q, 0);
        for (size_t i = 0; i < rmi.size(); i++) rmi_ntt[i] = rmi[i];
        ntt_fast(rmi_ntt.data(), n_q, 0);
        
        n_qm = 1;
        while (n_qm < qlen + (int)m.size() - 1) n_qm <<= 1;
        m_ntt.assign(n_qm, 0);
        for (size_t i = 0; i < m.size(); i++) m_ntt[i] = m[i];
        ntt_fast(m_ntt.data(), n_qm, 0);
    }

    poly operator()(const poly &a) const {
        if ((int)a.size() - 1 < d) {
            poly r = a;
            for (auto &x : r) x = ((x % 3) + 3) % 3;
            strip(r);
            return r;
        }
        int da = a.size() - 1, qlen = da - d + 1;
        
        for (int i = 0; i < qlen; i++) {
            int idx = (int)a.size() - 1 - i;
            fa_buf[i] = (idx >= 0) ? a[idx] : 0;
        }
        for (int i = qlen; i < n_q; i++) fa_buf[i] = 0;
        ntt_fast(fa_buf, n_q, 0);
        for (int i = 0; i < n_q; i++) fa_buf[i] = fa_buf[i] * rmi_ntt[i] % MOD;
        ntt_fast(fa_buf, n_q, 1);
        
        for (int i = 0; i < qlen; i++) {
            ll v = fa_buf[qlen - 1 - i] % 3;
            if (v < 0) v += 3;
            fb_buf[i] = v;
        }
        for (int i = qlen; i < n_qm; i++) fb_buf[i] = 0;
        ntt_fast(fb_buf, n_qm, 0);
        for (int i = 0; i < n_qm; i++) fb_buf[i] = fb_buf[i] * m_ntt[i] % MOD;
        ntt_fast(fb_buf, n_qm, 1);
        
        poly r(d);
        for (int i = 0; i < d; i++) {
            int va = (i < (int)a.size()) ? a[i] : 0;
            int vqm = fb_buf[i] % 3;
            r[i] = ((va - vqm) % 3 + 3) % 3;
        }
        strip(r);
        return r;
    }
};

// B = (A o t) mod z^d, all coefficients in 0..2.
void compose_t(const int *A, int d, int *B) {
    if (d <= 1) { if (d == 1) B[0] = A[0]; return; }
    int L = (d + 2) / 3;
    vector<int> Ar(L), C[3];
    for (int r = 0; r < 3; r++) {
        fill(Ar.begin(), Ar.end(), 0);
        for (int m = 0; 3 * m + r < d; m++) Ar[m] = A[3 * m + r];
        C[r].assign(L, 0);
        compose_t(Ar.data(), L, C[r].data());
    }
    // B = C0(z^3) + t C1(z^3) + t^2 C2(z^3), t = -z - z^2, t^2 = z^2 - z^3 + z^4
    vector<int> acc(d + 5, 0);
    for (int m = 0; m < L; m++) {
        acc[3 * m] += C[0][m];
        acc[3 * m + 1] += 2 * C[1][m];
        acc[3 * m + 2] += 2 * C[1][m] + C[2][m];
        acc[3 * m + 3] += 2 * C[2][m];
        acc[3 * m + 4] += C[2][m];
    }
    for (int i = 0; i < d; i++) B[i] = acc[i] % 3;
}

// A with (A o t) == B mod z^d.
void uncompose_t(const int *B, int d, int *A) {
    if (d <= 1) { if (d == 1) A[0] = B[0]; return; }
    int L[3];
    for (int r = 0; r < 3; r++) L[r] = (d - r + 2) / 3;
    // B0 = C0 - y C2, B1 = -C1 + y C2, B2 = -C1 + C2  =>  C2 = (B2 - B1) / (1 - y)
    vector<int> C[3];
    C[2].resize(L[2]);
    for (int m = 0, s = 0; m < L[2]; m++) {
        s = (s + B[3 * m + 2] + 3 - B[3 * m + 1]) % 3;
        C[2][m] = s;
    }
    C[1].resize(L[1]);
    C[0].resize(L[0]);
    for (int m = 0; m < L[1]; m++) C[1][m] = ((m ? C[2][m - 1] : 0) + 3 - B[3 * m + 1]) % 3;
    for (int m = 0; m < L[0]; m++) C[0][m] = (B[3 * m] + (m ? C[2][m - 1] : 0)) % 3;
    vector<int> Ar(L[0]);
    for (int r = 0; r < 3; r++) {
        uncompose_t(C[r].data(), L[r], Ar.data());
        for (int m = 0; m < L[r]; m++) A[3 * m + r] = Ar[m];
    }
}

inline int binom_mod3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int ans = 1;
    while (n > 0 || k > 0) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        if (ni == 2 && ki == 1) ans = ans * 2 % 3;
        n /= 3;
        k /= 3;
    }
    return ans;
}

// (-1)^(n-1) (x - 1) F_n(x) / x: monic, degree n - 1.
poly get_chi(int n) {
    vector<int> f(n + 1, 0); // F_n = sum_j (-1)^j C(j, n-1-j) x^j
    for (int j = (n - 1) / 2; j < n; j++) {
        int b = binom_mod3(j, n - 1 - j);
        if (b) f[j] = j % 2 ? (3 - b) % 3 : b;
    }
    int sign = (n - 1) % 2 ? 2 : 1;
    poly p(n);
    for (int i = 0; i < n; i++) p[i] = (f[i] + 3 - f[i + 1]) * sign % 3;
    return p;
}

int main() {
    ios::sync_with_stdio(0);
    cin.tie(0);
    int n;
    ll k;
    string col;
    if (!(cin >> n >> k >> col)) return 0;
    vector<int> w(n);
    for (int i = 0; i < n; i++) w[i] = col[i] == 'W' ? 0 : col[i] == 'R' ? 1 : 2;
    auto print = [&](const vector<int> &v) {
        string out(n, ' ');
        for (int i = 0; i < n; i++) out[i] = "WRG"[v[i]];
        cout << out << "\n";
    };
    if (n == 1) { print(w); return 0; }

    for (int i = 0; i + 1 < n; i++) w[i] = w[i + 1] = (6 - w[i] - w[i + 1]) % 3;
    if (k == 1 || n == 2) { print(w); return 0; }

    init_ntt();
    const int d = n - 1;

    // Cat 0's colors: (1 - z) A(t) == w  =>  A(t) == w / (1 - z), a prefix sum.
    vector<int> pre(d), a(2 * d - 1, 0);
    for (int i = 0, s = 0; i < d; i++) pre[i] = s = (s + w[i]) % 3;
    uncompose_t(pre.data(), d, a.data());

    // Extend with chi: sum_j a_j x^j = N(x) / rev(chi)(x), N = (A rev(chi)) mod x^d.
    poly chi = get_chi(n);
    poly rchi = prev_p(chi, d + 1);
    poly rinv = pinv_fast(rchi, 2 * d - 1);
    poly num = pmul_fast(poly(a.begin(), a.begin() + d), rchi);
    num.resize(d, 0);
    strip(num);
    poly full = pmul_fast(num, rinv);
    full.resize(2 * d - 1, 0);
    for (int i = 0; i < 2 * d - 1; i++) a[i] = full[i];

    // r = x^(k-1) mod chi.
    FastMod fmod(chi);
    poly rem = {1}, base = {0, 1};
    for (ll e = k - 1; e > 0; e >>= 1) {
        if (e & 1) rem = fmod(pmul_fast(rem, base));
        if (e > 1) base = fmod(pmul_fast(base, base));
    }
    rem.resize(d, 0);

    // a_{k-1+j} = sum_i r_i a_{i+j}: the middle of rev(r) * a.
    poly rr(rem.rbegin(), rem.rend());
    strip(rr);
    poly prod = pmul_fast(rr, poly(a.begin(), a.end()));
    prod.resize(3 * d, 0);
    vector<int> ak(d), y(d);
    for (int j = 0; j < d; j++) ak[j] = prod[d - 1 + j];

    compose_t(ak.data(), d, y.data());
    vector<int> res(n);
    for (int i = 0; i < d; i++) res[i] = (y[i] + 3 - (i ? y[i - 1] : 0)) % 3; // times (1 - z)
    res[n - 1] = res[n - 2];
    print(res);
}
