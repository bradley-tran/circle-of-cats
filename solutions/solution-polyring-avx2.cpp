// Same algorithm as solution-polyring.cpp; only the NTT (and the mod-3
// reductions around it) are rewritten for AVX2.
#pragma GCC target("avx2")
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;

using int64 = long long;
using u32 = uint32_t;
using u64 = uint64_t;
using Poly = vector<u32>;

namespace NTT {
constexpr u32 MOD = 998244353;
constexpr u32 ROOT = 3;
constexpr int MAX_SIZE = 1 << 21;

// Once a sub-transform has at most BLOCK elements, all of its remaining
// levels run back to back while it (and its twiddles) stay in L2.
constexpr int BLOCK = 1 << 15;

constexpr u32 inverse_mod_2_32(u32 m) {
    u32 x = m;  // correct to 3 bits for odd m; each Newton step doubles that
    for (int i = 0; i < 4; ++i) x *= 2 - m * x;
    return x;
}
constexpr u32 MOD_INV = inverse_mod_2_32(MOD);
static_assert(MOD * MOD_INV == 1u);

u32 mod_pow(u64 a, u64 e) {
    u64 result = 1;
    for (a %= MOD; e > 0; e >>= 1, a = a * a % MOD) {
        if (e & 1) result = result * a % MOD;
    }
    return static_cast<u32>(result);
}

u32 to_montgomery(u32 x) { return static_cast<u32>((u64(x) << 32) % MOD); }

alignas(32) u32 buffer_a[MAX_SIZE];
alignas(32) u32 buffer_b[MAX_SIZE];

// twiddle[len + j] = w^j and inv_twiddle[len + j] = w^(-j) for 0 <= j < len,
// where w is a primitive (2 len)-th root of unity; stored in Montgomery form.
alignas(32) u32 twiddle[MAX_SIZE];
alignas(32) u32 inv_twiddle[MAX_SIZE];
int prepared_size = 0;

void prepare(int n) {
    if (n <= prepared_size) return;
    const int half = n / 2;
    const u64 w = mod_pow(ROOT, (MOD - 1) / n);
    u64 power = 1;
    for (int j = 0; j < half; ++j, power = power * w % MOD) {
        twiddle[half + j] = to_montgomery(static_cast<u32>(power));
    }
    // A (2 len)-th root is the square of a (4 len)-th root.
    for (int len = half / 2; len >= 1; len /= 2) {
        for (int j = 0; j < len; ++j) twiddle[len + j] = twiddle[2 * len + 2 * j];
    }
    // w^(-j) = w^(2 len - j) = -w^(len - j).
    for (int len = 1; len < n; len *= 2) {
        inv_twiddle[len] = twiddle[len];
        for (int j = 1; j < len; ++j) inv_twiddle[len + j] = MOD - twiddle[2 * len - j];
    }
    prepared_size = n;
}

// ---- 8 lanes of Montgomery arithmetic, R = 2^32. Residues live lazily in
// [0, 2 MOD); 4 MOD < 2^32 leaves room for one unreduced addition.

inline __m256i load(const u32* p) { return _mm256_load_si256(reinterpret_cast<const __m256i*>(p)); }
inline void store(u32* p, __m256i x) { _mm256_store_si256(reinterpret_cast<__m256i*>(p), x); }

// a * b / R, in (0, 2 MOD). Requires a * b < R * MOD per lane, which holds
// when both are below 2 MOD, or when b < MOD.
inline __m256i mont_mul(__m256i a, __m256i b) {
    const __m256i mod = _mm256_set1_epi32(MOD);
    const __m256i mod_inv = _mm256_set1_epi32(MOD_INV);
    const __m256i prod_even = _mm256_mul_epu32(a, b);
    const __m256i prod_odd = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), _mm256_srli_epi64(b, 32));
    const __m256i qm_even = _mm256_mul_epu32(_mm256_mul_epu32(prod_even, mod_inv), mod);
    const __m256i qm_odd = _mm256_mul_epu32(_mm256_mul_epu32(prod_odd, mod_inv), mod);
    // The low halves of a*b and q*MOD agree, so the result is the high-half difference.
    const __m256i prod_high = _mm256_blend_epi32(_mm256_srli_epi64(prod_even, 32), prod_odd, 0xAA);
    const __m256i qm_high = _mm256_blend_epi32(_mm256_srli_epi64(qm_even, 32), qm_odd, 0xAA);
    return _mm256_add_epi32(_mm256_sub_epi32(prod_high, qm_high), mod);
}

inline __m256i add(__m256i a, __m256i b) {
    const __m256i mod2 = _mm256_set1_epi32(2 * MOD);
    const __m256i sum = _mm256_add_epi32(a, b);
    return _mm256_min_epu32(sum, _mm256_sub_epi32(sum, mod2));
}

inline __m256i sub(__m256i a, __m256i b) {
    const __m256i mod2 = _mm256_set1_epi32(2 * MOD);
    const __m256i diff = _mm256_sub_epi32(a, b);
    return _mm256_min_epu32(diff, _mm256_add_epi32(diff, mod2));
}

// a - b + 2 MOD, in (0, 4 MOD): not reduced, but a valid mont_mul operand
// against a twiddle.
inline __m256i sub_lazy(__m256i a, __m256i b) {
    return _mm256_sub_epi32(_mm256_add_epi32(a, _mm256_set1_epi32(2 * MOD)), b);
}

// Butterfly with twiddle 1 on each adjacent pair of lanes: (x, y) -> (x + y, x - y).
inline __m256i butterfly_adjacent(__m256i x) {
    const __m256i swapped = _mm256_shuffle_epi32(x, 0xB1);
    return _mm256_blend_epi32(add(x, swapped), sub(swapped, x), 0xAA);
}

// ---- Forward transform: decimation in frequency with natural-order input and
// bit-reversed output, so neither direction needs a bit-reversal pass. Level
// "len" maps each pair (u, v) = (a[j], a[j + len]) to (u + v, (u - v) w^j).

// One level, len >= 8, on every block of 2 len elements in a[0, n).
void forward_radix2(u32* a, int n, int len) {
    const u32* w = twiddle + len;
    for (int s = 0; s < n; s += 2 * len) {
        for (int j = 0; j < len; j += 8) {
            u32* p = a + s + j;
            const __m256i u = load(p), v = load(p + len);
            store(p, add(u, v));
            store(p + len, mont_mul(sub_lazy(u, v), load(w + j)));
        }
    }
}

// Levels 2q and q fused (q >= 8), halving the passes over memory.
void forward_radix4(u32* a, int n, int q) {
    const u32* w_outer = twiddle + 2 * q;
    const u32* w_inner = twiddle + q;
    for (int s = 0; s < n; s += 4 * q) {
        for (int j = 0; j < q; j += 8) {
            u32* p = a + s + j;
            const __m256i a0 = load(p), a1 = load(p + q), a2 = load(p + 2 * q), a3 = load(p + 3 * q);
            const __m256i b0 = add(a0, a2);
            const __m256i b1 = add(a1, a3);
            const __m256i b2 = mont_mul(sub_lazy(a0, a2), load(w_outer + j));
            const __m256i b3 = mont_mul(sub_lazy(a1, a3), load(w_outer + q + j));
            const __m256i w = load(w_inner + j);
            store(p, add(b0, b1));
            store(p + q, mont_mul(sub_lazy(b0, b1), w));
            store(p + 2 * q, add(b2, b3));
            store(p + 3 * q, mont_mul(sub_lazy(b2, b3), w));
        }
    }
}

// Levels 4, 2, 1 inside registers, 16 elements at a time. Their twiddles are
// the same for every block.
void forward_tail(u32* a, int n) {
    const u32* t = twiddle;
    const __m256i w8 = _mm256_setr_epi32(t[4], t[5], t[6], t[7], t[4], t[5], t[6], t[7]);
    const __m256i w4 = _mm256_setr_epi32(t[2], t[3], t[2], t[3], t[2], t[3], t[2], t[3]);
    for (int s = 0; s < n; s += 16) {
        __m256i x = load(a + s), y = load(a + s + 8);
        // len 4: u = [x0..x3 | y0..y3], v = [x4..x7 | y4..y7]
        __m256i u = _mm256_permute2x128_si256(x, y, 0x20);
        __m256i v = _mm256_permute2x128_si256(x, y, 0x31);
        __m256i lo = add(u, v), hi = mont_mul(sub_lazy(u, v), w8);
        x = _mm256_permute2x128_si256(lo, hi, 0x20);
        y = _mm256_permute2x128_si256(lo, hi, 0x31);
        // len 2: u = [x0 x1 y0 y1 | x4 x5 y4 y5], v = [x2 x3 y2 y3 | x6 x7 y6 y7]
        u = _mm256_unpacklo_epi64(x, y);
        v = _mm256_unpackhi_epi64(x, y);
        lo = add(u, v);
        hi = mont_mul(sub_lazy(u, v), w4);
        x = _mm256_unpacklo_epi64(lo, hi);
        y = _mm256_unpackhi_epi64(lo, hi);
        // len 1
        store(a + s, butterfly_adjacent(x));
        store(a + s + 8, butterfly_adjacent(y));
    }
}

void forward_block(u32* a, int n) {
    int len = n / 2;
    if ((__builtin_ctz(n) - 3) % 2 == 1) {
        forward_radix2(a, n, len);
        len /= 2;
    }
    for (; len >= 16; len /= 4) forward_radix4(a, n, len / 2);
    forward_tail(a, n);
}

// Depth first above BLOCK, so each sub-transform is finished while it is
// still cached.
void forward(u32* a, int n) {
    if (n <= BLOCK) {
        forward_block(a, n);
    } else if (n / 4 >= BLOCK) {
        forward_radix4(a, n, n / 4);
        for (int i = 0; i < 4; ++i) forward(a + i * (n / 4), n / 4);
    } else {
        forward_radix2(a, n, n / 2);
        forward(a, n / 2);
        forward(a + n / 2, n / 2);
    }
}

// ---- Inverse transform: decimation in time, bit-reversed input, natural
// output, unnormalized. Level "len" maps (u, v) to (u + v w^-j, u - v w^-j).

void inverse_radix2(u32* a, int n, int len) {
    const u32* w = inv_twiddle + len;
    for (int s = 0; s < n; s += 2 * len) {
        for (int j = 0; j < len; j += 8) {
            u32* p = a + s + j;
            const __m256i u = load(p), v = mont_mul(load(p + len), load(w + j));
            store(p, add(u, v));
            store(p + len, sub(u, v));
        }
    }
}

// Levels q and 2q fused (q >= 8).
void inverse_radix4(u32* a, int n, int q) {
    const u32* w_inner = inv_twiddle + q;
    const u32* w_outer = inv_twiddle + 2 * q;
    for (int s = 0; s < n; s += 4 * q) {
        for (int j = 0; j < q; j += 8) {
            u32* p = a + s + j;
            const __m256i w = load(w_inner + j);
            const __m256i a0 = load(p), a2 = load(p + 2 * q);
            const __m256i a1 = mont_mul(load(p + q), w), a3 = mont_mul(load(p + 3 * q), w);
            const __m256i b0 = add(a0, a1), b1 = sub(a0, a1);
            const __m256i b2 = mont_mul(add(a2, a3), load(w_outer + j));
            const __m256i b3 = mont_mul(sub(a2, a3), load(w_outer + q + j));
            store(p, add(b0, b2));
            store(p + q, add(b1, b3));
            store(p + 2 * q, sub(b0, b2));
            store(p + 3 * q, sub(b1, b3));
        }
    }
}

void inverse_head(u32* a, int n) {
    const u32* t = inv_twiddle;
    const __m256i w8 = _mm256_setr_epi32(t[4], t[5], t[6], t[7], t[4], t[5], t[6], t[7]);
    const __m256i w4 = _mm256_setr_epi32(t[2], t[3], t[2], t[3], t[2], t[3], t[2], t[3]);
    for (int s = 0; s < n; s += 16) {
        // len 1
        __m256i x = butterfly_adjacent(load(a + s));
        __m256i y = butterfly_adjacent(load(a + s + 8));
        // len 2
        __m256i u = _mm256_unpacklo_epi64(x, y);
        __m256i v = mont_mul(_mm256_unpackhi_epi64(x, y), w4);
        __m256i lo = add(u, v), hi = sub(u, v);
        x = _mm256_unpacklo_epi64(lo, hi);
        y = _mm256_unpackhi_epi64(lo, hi);
        // len 4
        u = _mm256_permute2x128_si256(x, y, 0x20);
        v = mont_mul(_mm256_permute2x128_si256(x, y, 0x31), w8);
        lo = add(u, v);
        hi = sub(u, v);
        store(a + s, _mm256_permute2x128_si256(lo, hi, 0x20));
        store(a + s + 8, _mm256_permute2x128_si256(lo, hi, 0x31));
    }
}

void inverse_block(u32* a, int n) {
    inverse_head(a, n);
    int len = 8;
    int levels = __builtin_ctz(n) - 3;
    for (; levels >= 2; levels -= 2, len *= 4) inverse_radix4(a, n, len);
    if (levels == 1) inverse_radix2(a, n, len);
}

void inverse(u32* a, int n) {
    if (n <= BLOCK) {
        inverse_block(a, n);
    } else if (n / 4 >= BLOCK) {
        for (int i = 0; i < 4; ++i) inverse(a + i * (n / 4), n / 4);
        inverse_radix4(a, n, n / 4);
    } else {
        inverse(a, n / 2);
        inverse(a + n / 2, n / 2);
        inverse_radix2(a, n, n / 2);
    }
}

// a[i] <- a[i] * b[i] / n, in (0, 2 MOD).
void pointwise(u32* a, const u32* b, int n) {
    const u64 r = (u64(1) << 32) % MOD;
    // mont_mul twice divides by R^2, so fold R^2 into the 1/n factor.
    const __m256i scale = _mm256_set1_epi32(static_cast<int>(mod_pow(n, MOD - 2) * r % MOD * r % MOD));
    for (int i = 0; i < n; i += 8) {
        store(a + i, mont_mul(mont_mul(load(a + i), load(b + i)), scale));
    }
}

void load_poly(u32* buffer, const Poly& a, int n) {
    copy(a.begin(), a.end(), buffer);
    fill(buffer + a.size(), buffer + n, 0u);
}

// buffer_a <- a * b (or a * a) as exact integers, in [0, 2 MOD). Every
// ordinary coefficient is at most 4(deg+1), hence far below MOD.
void convolution(const Poly& a, const Poly& b, int n, bool square) {
    prepare(n);
    load_poly(buffer_a, a, n);
    forward(buffer_a, n);
    if (square) {
        pointwise(buffer_a, buffer_a, n);
    } else {
        load_poly(buffer_b, b, n);
        forward(buffer_b, n);
        pointwise(buffer_a, buffer_b, n);
    }
    inverse(buffer_a, n);
}
}  // namespace NTT

class PolynomialRing {
public:
    // Arithmetic in GF(3)[z] / (z^degree + z + 1).
    explicit PolynomialRing(int degree) : degree_(degree) {
        ntt_size_ = 16;
        while (ntt_size_ < 2 * degree - 1) ntt_size_ <<= 1;
    }

    Poly multiply(const Poly& a, const Poly& b) const {
        NTT::convolution(a, b, ntt_size_, false);
        return reduce_product(NTT::buffer_a);
    }

    Poly square(const Poly& a) const {
        NTT::convolution(a, a, ntt_size_, true);
        return reduce_product(NTT::buffer_a);
    }

    Poly cube(const Poly& a) const {
        // Frobenius in characteristic three:
        // (sum a_i z^i)^3 = sum a_i z^(3i).
        const int d = degree_;
        vector<u32> f(3 * d, 0);
        for (int i = 0; i < d; ++i) f[3 * i] = a[i];
        // z^(d+j) = -z^(j+1) - z^j, and -1 == 2. Fold degrees [2d-1, 3d-2)
        // onto [d-1, 2d-1) first, then [d, 2d-1) onto [0, d); neither pass
        // folds onto its own input range. Entries stay below 51, reduced at the end.
        for (int j = d - 1; j < 2 * d - 1; ++j) {
            f[j] += 2 * f[j + d] + (j >= d ? 2 * f[j + d - 1] : 0);
        }
        f[2 * d - 1] = 0;  // folded above; the second pass reads it
        Poly result(d);
        result[0] = (f[0] + 2 * f[d]) % 3;
        for (int j = 1; j < d; ++j) result[j] = (f[j] + 2 * (f[j + d] + f[j + d - 1])) % 3;
        return result;
    }

private:
    int degree_;
    int ntt_size_;

    // c holds a product of two ring elements (degree <= 2d-2, zero above) in
    // [0, 2 MOD); fold it with z^(d+j) = -z^(j+1) - z^j.
    Poly reduce_product(const u32* c) const {
        const int d = degree_;
        auto exact = [](u32 x) { return x >= NTT::MOD ? x - NTT::MOD : x; };
        Poly result(d);
        result[0] = (exact(c[0]) + 2 * exact(c[d])) % 3;
        for (int j = 1; j < d; ++j) {
            result[j] = (exact(c[j]) + 2 * (exact(c[d + j]) + exact(c[d + j - 1]))) % 3;
        }
        return result;
    }
};

int third_color(int a, int b) {
    // This also returns a when a == b, since -2a == a in GF(3).
    return (6 - a - b) % 3;
}

void sweep(vector<int>& color) {
    const int n = static_cast<int>(color.size());
    if (n == 1) return;

    const int first_interaction = third_color(color[0], color[1]);
    int carry = first_interaction;
    for (int i = 1; i + 1 < n; ++i) {
        carry = third_color(carry, color[i + 1]);
        color[i] = carry;
    }

    carry = third_color(carry, first_interaction);
    color[0] = color[n - 1] = carry;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    int n;
    int64 k;
    string input;
    cin >> n >> k >> input;

    vector<int> color(n);
    for (int i = 0; i < n; ++i) {
        color[i] = input[i] == 'W' ? 0 : input[i] == 'R' ? 1 : 2;
    }

    if (k > 0) sweep(color);

    // With at most three cats, every state reached after one sweep is fixed.
    if (k > 1 && n >= 4) {
        const int degree = n - 1;
        const PolynomialRing ring(degree);

        // After one sweep color[0] == color[n-1]. Encode the independent
        // coordinates as -color[0] + sum_{i=1}^{n-2} color[i] z^i.
        Poly encoded(color.begin(), color.end() - 1);
        encoded[0] = (3 - encoded[0]) % 3;

        // In this encoding one reverse sweep is multiplication by
        // t = -z-z^2 modulo z^(n-1)+z+1. This is t^(-1):
        //   even degree: 1,2,1,2,...,1,0
        //   odd degree:  0,2,1,2,...,1,2,2
        Poly inverse_t(degree, 0);
        inverse_t[0] = (degree % 2 == 0 ? 1 : 0);
        for (int i = 1; i + 1 < degree; ++i) {
            inverse_t[i] = (i % 2 == 1 ? 2 : 1);
        }
        inverse_t[degree - 1] = (degree % 2 == 1 ? 2 : 0);

        // Apply t^(-(k-1)). Base three makes each base update a cheap
        // Frobenius cube; only nonzero ternary digits require NTT products.
        int64 exponent = k - 1;
        Poly base = move(inverse_t);
        while (exponent > 0) {
            const int digit = exponent % 3;
            if (digit == 1) {
                encoded = ring.multiply(encoded, base);
            } else if (digit == 2) {
                const Poly base_squared = ring.square(base);
                encoded = ring.multiply(encoded, base_squared);
            }
            exponent /= 3;
            if (exponent > 0) base = ring.cube(base);
        }

        color[0] = (3 - encoded[0]) % 3;
        for (int i = 1; i < degree; ++i) color[i] = encoded[i];
        color[n - 1] = color[0];
    }

    static constexpr char SYMBOL[] = {'W', 'R', 'G'};
    for (int value : color) cout << SYMBOL[value];
    cout << '\n';
    return 0;
}
