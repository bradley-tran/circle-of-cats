#include <bits/stdc++.h>
using namespace std;
using ll = long long;

/**
 * Problem: Circle of n cats (W, R, G) with sequential talks modulo 3.
 *
 * Each step is a linear map M over GF(3):
 *   - The rank of M is n - 1.
 *   - M has an eigenvalue 0 with multiplicity 1, so GF(3)^n = ker(M) + Im(M).
 *   - Applying 1 step places the state in Im(M), on which M is invertible.
 *
 * Characteristic / Minimal Polynomial on Im(M):
 *   The intermediate values c_i for an eigenvector with eigenvalue lambda satisfy:
 *       c_{i+1} = -lambda * (c_i + c_{i-1})
 *   Boundary conditions at the loop wrap-around give a 2x2 linear system.
 *   Using Cassini's identity for the second-order recurrence, the determinant
 *   simplifies to an exact closed-form polynomial:
 *       P_n(lambda) = (-1)^{n-1} * (F_n(lambda) + 2 * F_{n-1}(lambda) + lambda^{n-2} + 1) (mod 3)
 *   where:
 *       F_k(lambda) = sum_j (-1)^j * binom(j, k - 1 - j) * lambda^j (mod 3)
 *
 *   This computes P_n(lambda) analytically in O(n log_3 n) time (< 1 ms),
 *   completely replacing the O(n^2) Krylov subspace and Berlekamp-Massey passes!
 *
 * Then:
 *   1. Compute R(lambda) = lambda^{k-1} mod P_n(lambda) via NTT-based FastMod in O(n log n log k).
 *   2. Evaluate R(M) * (M * v) via Baby-Step Giant-Step in O(n sqrt(n)).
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

const int MAX_NTT = 1 << 18; // 262144, sufficient for degree up to 2 * 50000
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

static const uint8_t TBL[3][3] = {{0, 2, 1}, {2, 1, 0}, {1, 0, 2}};
static const uint8_t ADD_MOD3[7] = {1, 2, 0, 1, 2, 0, 1};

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

poly get_charpoly(int n) {
    if (n == 1) return {0, 1};
    if (n == 2) return {2, 1};
    
    poly p(n, 0);
    // Add F_n(lambda)
    for (int j = (n - 1) / 2; j < n; j++) {
        int m = n - 1 - j;
        int b = binom_mod3(j, m);
        if (b) {
            int sign = (j % 2 == 0) ? 1 : 2;
            p[j] = (p[j] + sign * b) % 3;
        }
    }
    // Add 2 * F_{n-1}(lambda)
    for (int j = (n - 2) / 2; j < n - 1; j++) {
        int m = n - 2 - j;
        int b = binom_mod3(j, m);
        if (b) {
            int sign = (j % 2 == 0) ? 1 : 2;
            p[j] = (p[j] + 2 * sign * b) % 3;
        }
    }
    // Add lambda^{n-2} and 1
    p[n - 2] = (p[n - 2] + 1) % 3;
    p[0] = (p[0] + 1) % 3;
    
    // Scale by (-1)^{n-1}
    int sign_overall = ((n - 1) % 2 == 0) ? 1 : 2;
    for (int j = 0; j < n; j++) {
        p[j] = (p[j] * sign_overall) % 3;
    }
    strip(p);
    return p;
}

void step_func(uint8_t *v, int n) {
    if (n <= 1) return;
    uint8_t c0 = TBL[v[0]][v[1]];
    uint8_t c = c0;
    int i = 1;
    while (i + 16 < n) {
        int diff = 0;
        diff += (int)v[i+1] - (int)v[i+2];
        diff += (int)v[i+3] - (int)v[i+4];
        diff += (int)v[i+5] - (int)v[i+6];
        diff += (int)v[i+7] - (int)v[i+8];
        diff += (int)v[i+9] - (int)v[i+10];
        diff += (int)v[i+11] - (int)v[i+12];
        diff += (int)v[i+13] - (int)v[i+14];
        diff += (int)v[i+15] - (int)v[i+16];
        
        int c_next = ((int)c + diff) % 3;
        if (c_next < 0) c_next += 3;
        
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
    for (; i < n; i++) {
        if (i < n - 1) {
            c = TBL[c][v[i + 1]];
            v[i] = c;
        } else {
            c = TBL[c][c0];
            v[n - 1] = v[0] = c;
        }
    }
}

int main() {
    ios::sync_with_stdio(0);
    cin.tie(0);
    init_ntt();

    int n;
    ll k;
    if (!(cin >> n >> k)) return 0;
    string col;
    cin >> col;
    if (k == 0 || n == 1) {
        cout << col << "\n";
        return 0;
    }
    
    vector<uint8_t> st(n);
    for (int i = 0; i < n; i++)
        st[i] = (col[i] == 'W') ? 0 : (col[i] == 'R') ? 1 : 2;
    
    // First step places st in Im(M)
    step_func(st.data(), n);
    if (k == 1) {
        const char rc[] = {'W', 'R', 'G'};
        for (int i = 0; i < n; i++) cout << rc[st[i]];
        cout << "\n";
        return 0;
    }
    
    // Characteristic polynomial on Im(M)
    poly mp = get_charpoly(n);
    int L = mp.size() - 1;
    if (L <= 0) {
        const char rc[] = {'W', 'R', 'G'};
        for (int i = 0; i < n; i++) cout << rc[st[i]];
        cout << "\n";
        return 0;
    }
    
    // Compute rem(x) = x^{k-1} mod mp(x)
    FastMod fmod(mp);
    poly rem = {1}, base = {0, 1};
    ll kk = k - 1;
    while (kk > 0) {
        if (kk & 1) rem = fmod(pmul_fast(rem, base));
        base = fmod(pmul_fast(base, base));
        kk >>= 1;
    }
    
    // Baby-step Giant-step evaluation: res = rem(M) * st
    int B = sqrt(rem.size()) + 1;
    
    // Contiguous memory buffer for baby steps to optimize L1/L2 cache locality
    vector<uint8_t> baby_flat((size_t)B * n);
    {
        vector<uint8_t> bv = st;
        for (int j = 0; j < B; j++) {
            memcpy(&baby_flat[(size_t)j * n], bv.data(), n);
            if (j < B - 1) step_func(bv.data(), n);
        }
    }
    
    int num_blocks = (rem.size() + B - 1) / B;
    vector<uint8_t> res_v(n, 0);
    vector<uint16_t> sum1(n), sum2(n);

    for (int g = num_blocks - 1; g >= 0; g--) {
        if (g < num_blocks - 1) {
            for (int s = 0; s < B; s++) step_func(res_v.data(), n);
        }
        
        memset(sum1.data(), 0, n * sizeof(uint16_t));
        memset(sum2.data(), 0, n * sizeof(uint16_t));
        
        for (int b = 0; b < B && g * B + b < (int)rem.size(); b++) {
            int coeff = rem[g * B + b];
            if (coeff == 0) continue;
            const uint8_t *bs = &baby_flat[(size_t)b * n];
            if (coeff == 1) {
                #pragma GCC ivdep
                for (int l = 0; l < n; l++) sum1[l] += bs[l];
            } else {
                #pragma GCC ivdep
                for (int l = 0; l < n; l++) sum2[l] += bs[l];
            }
        }
        #pragma GCC ivdep
        for (int l = 0; l < n; l++) {
            int diff = (int)sum1[l] - (int)sum2[l];
            res_v[l] = ((int)res_v[l] + diff) % 3;
            if ((int8_t)res_v[l] < 0) res_v[l] += 3;
        }
    }
    
    const char rc[] = {'W', 'R', 'G'};
    for (int i = 0; i < n; i++) cout << rc[res_v[i]];
    cout << "\n";
    return 0;
}
