// Same algorithm as solution-pure.cpp, rewritten for AVX2: the powering runs on
// bit-sliced trits, and the convolution uses the AVX2 NTT from
// solution-polyring-avx2.cpp.
//
// solution-pure.cpp gets the answer a[N .. N+d-1] of the recurrence
// a[j] = -(a[j-1] + a[j-d]), d = n-1, N = (k-1)n, by correlating a[0 .. 2d-2]
// with r = x^N mod P, P(x) = x^d + x^(d-1) + 1, taken in reverse:
// ra[i] = r[d-1-i]. Reducing modulo P folds x^j onto x^(j-1), the very next
// coefficient to fold, so that loop is one long dependency chain. The reversal
// removes it: with z = 1/x,
//     ra(z) = z^(d-1) r(1/z) = z^(d-1-N)   in GF(3)[z] / (z^d + z + 1),
// the ring of the polynomial-ring solution, where a fold lands d-1 or d places
// down. So this solution computes ra = z^(-M), M = N - (d-1), directly.
#pragma GCC target("avx2")
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;

using int64 = long long;
using u32 = uint32_t;
using u64 = uint64_t;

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

// twiddle[len + j] = w^j for 0 <= j < len, where w is a primitive (2 len)-th
// root of unity; stored in Montgomery form. Both directions use it.
alignas(32) u32 twiddle[MAX_SIZE];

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

// Only three transforms share the table, so it has to be cheap to build: eight
// powers directly, then w^(m+j) = w^m w^j doubles the filled prefix eight lanes
// at a time, and each lower level takes every other entry of the one above.
// Requires n >= 16.
void prepare(int n) {
    const int half = n / 2;
    const u32 w = mod_pow(ROOT, (MOD - 1) / n);
    u32* top = twiddle + half;
    u64 power = 1;
    for (int j = 0; j < 8; ++j, power = power * w % MOD) top[j] = to_montgomery(static_cast<u32>(power));
    const __m256i mod = _mm256_set1_epi32(MOD);
    for (int m = 8; m < half; m *= 2) {
        const __m256i step = _mm256_set1_epi32(to_montgomery(mod_pow(w, m)));
        for (int j = 0; j < m; j += 8) {
            const __m256i x = mont_mul(load(top + j), step);
            store(top + m + j, _mm256_min_epu32(x, _mm256_sub_epi32(x, mod)));
        }
    }
    // A (2 len)-th root is the square of a (4 len)-th root.
    for (int len = half / 2; len >= 8; len /= 2) {
        for (int j = 0; j < len; j += 8) {
            const __m256 lo = _mm256_castsi256_ps(load(twiddle + 2 * len + 2 * j));
            const __m256 hi = _mm256_castsi256_ps(load(twiddle + 2 * len + 2 * j + 8));
            const __m256i even = _mm256_castps_si256(_mm256_shuffle_ps(lo, hi, 0x88));
            store(twiddle + len + j, _mm256_permute4x64_epi64(even, 0xD8));
        }
    }
    for (int len = min(4, half / 2); len >= 1; len /= 2) {
        for (int j = 0; j < len; ++j) twiddle[len + j] = twiddle[2 * len + 2 * j];
    }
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
// output, unnormalized. Level "len" maps (u, v) to (u + v w^j, u - v w^j).
// With w^j where an inverse DFT has w^(-j), the output comes out reversed:
// position i holds n * c[-i mod n]. That saves a second twiddle table, and
// the caller just reads the result backwards.

void inverse_radix2(u32* a, int n, int len) {
    const u32* w = twiddle + len;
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
    const u32* w_inner = twiddle + q;
    const u32* w_outer = twiddle + 2 * q;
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
    const u32* t = twiddle;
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

// Cyclic convolution c = a * b of buffer_a and buffer_b; afterwards
// buffer_a[i] = c[-i mod n], in [0, 2 MOD). Coefficients below MOD are exact.
void convolve(int n) {
    prepare(n);
    forward(buffer_a, n);
    forward(buffer_b, n);
    pointwise(buffer_a, buffer_b, n);
    inverse(buffer_a, n);
}
}  // namespace NTT

// ---- Bit-sliced trits. Bit i of lo is set when trit i is 1 and bit i of hi
// when it is 2, so a u64 holds 64 trits and an AVX2 register 256. Negation
// swaps the planes, and a sum takes six logic operations:
//     t = (x.lo | y.hi) ^ (x.hi | y.lo),
//     (x + y).lo = (x.hi | y.hi) ^ t,   (x + y).hi = (x.lo | y.lo) ^ t.
struct Trits {
    vector<u64> lo, hi;

    explicit Trits(size_t words) : lo(words, 0), hi(words, 0) {}

    int get(int64 i) const {
        return static_cast<int>((lo[i >> 6] >> (i & 63) & 1) | (hi[i >> 6] >> (i & 63) & 1) << 1);
    }

    void set(int64 i, int t) {
        const u64 bit = u64(1) << (i & 63);
        lo[i >> 6] = (lo[i >> 6] & ~bit) | (t == 1 ? bit : 0);
        hi[i >> 6] = (hi[i >> 6] & ~bit) | (t == 2 ? bit : 0);
    }

    // Zeroes trit `from` and everything after it.
    void clear_from(int64 from) {
        const size_t w = from >> 6;
        const u64 keep = (u64(1) << (from & 63)) - 1;
        lo[w] &= keep;
        hi[w] &= keep;
        fill(lo.begin() + w + 1, lo.end(), 0);
        fill(hi.begin() + w + 1, hi.end(), 0);
    }
};

struct Word {
    u64 lo, hi;
};

inline Word add(Word x, Word y) {
    const u64 t = (x.lo | y.hi) ^ (x.hi | y.lo);
    return {(x.hi | y.hi) ^ t, (x.lo | y.lo) ^ t};
}

// Negates the trits selected by mask.
inline Word negate_where(Word x, u64 mask) {
    const u64 t = (x.lo ^ x.hi) & mask;
    return {x.lo ^ t, x.hi ^ t};
}

struct Vec {
    __m256i lo, hi;
};

inline Vec add(Vec x, Vec y) {
    const __m256i t = _mm256_xor_si256(_mm256_or_si256(x.lo, y.hi), _mm256_or_si256(x.hi, y.lo));
    return {_mm256_xor_si256(_mm256_or_si256(x.hi, y.hi), t), _mm256_xor_si256(_mm256_or_si256(x.lo, y.lo), t)};
}

int mod3(int x) { return (x % 3 + 3) % 3; }

// 64 bits of a plane, starting at bit pos. Planes are padded past their end.
inline u64 bits_at(const vector<u64>& plane, int64 pos) {
    const int64 w = pos >> 6;
    const int b = pos & 63;
    return b == 0 ? plane[w] : (plane[w] >> b) | (plane[w + 1] << (64 - b));
}

// out[p] = -(out[p-1] + in[p]) for 0 <= p < count, where in[p] is trit
// offset + p of `in` and out[-1] = carry. With y[p] = (-1)^(p+1) out[p] this is
// y[p] = y[p-1] + (-1)^p in[p], a prefix sum: six shifted additions per word.
void chain(const Trits& in, int64 offset, int64 count, int carry, Trits& out) {
    constexpr u64 ODD = 0xAAAAAAAAAAAAAAAAull;
    for (int64 w = 0; 64 * w < count; ++w) {
        const int64 pos = offset + 64 * w;
        Word x = negate_where({bits_at(in.lo, pos), bits_at(in.hi, pos)}, ODD);
        for (int shift = 1; shift < 64; shift *= 2) x = add(x, {x.lo << shift, x.hi << shift});
        x = add(x, {carry == 1 ? ~u64(0) : 0, carry == 2 ? ~u64(0) : 0});
        carry = static_cast<int>((x.lo >> 63) | (x.hi >> 63) << 1);  // y[63] = out[63]
        x = negate_where(x, ~ODD);
        out.lo[w] = x.lo;
        out.hi[w] = x.hi;
    }
    out.clear_from(count);
}

// ---- ra = z^(-M) in GF(3)[z] / (z^d + z + 1), for d >= 3.
//
// Horner over the base-3 digits of M: rho <- rho(z^3) z^(-e) for each digit e.
// S = rho(z^3) is rho spread out, S[3i] = rho[i] and zero elsewhere, of degree
// up to 3d-3. Folding it once with z^d = -1 - z, and twice with
// z^(2d) = (1 + z)^2, gives for 1 <= m < d
//     U[m] = S[m] - S[d+m] - S[d+m-1] + S[2d+m] - S[2d+m-1] + S[2d+m-2].
// Output trit m = 3q + j of the digit is U[m + e], and only the terms whose
// position is a multiple of 3 are nonzero: for each residue class j that is one
// to three of the six terms, each a copy of rho shifted by a fixed amount. So a
// digit is three signed sums of shifted copies of rho, 256 trits at a time,
// interleaved back together. U[0] and the wrap-around of z^(-e) are patched
// separately.

inline __m256i splat(u64 x) { return _mm256_set1_epi64x(static_cast<long long>(x)); }

// 256 bits of a plane, `right` bits past p (right + left = 64).
inline __m256i funnel(const u64* p, __m128i right, __m128i left) {
    const __m256i a = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(p));
    const __m256i b = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(p + 1));
    return _mm256_or_si256(_mm256_srl_epi64(a, right), _mm256_sll_epi64(b, left));
}

// Moves bit i to bit 3i, for x < 2^22.
inline __m256i spread(__m256i x) {
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 32)), splat(0x003F00000000FFFF));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 16)), splat(0x003F0000FF0000FF));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 8)), splat(0x300F00F00F00F00F));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 4)), splat(0x30C30C30C30C30C3));
    x = _mm256_and_si256(_mm256_or_si256(x, _mm256_slli_epi64(x, 2)), splat(0x9249249249249249));
    return x;
}

// a to bits 3i, b to 3i+1, c to 3i+2, each for i < 22 (bits past 63 drop out).
inline __m256i weave(__m256i a, __m256i b, __m256i c) {
    return _mm256_or_si256(spread(a), _mm256_or_si256(_mm256_slli_epi64(spread(b), 1), _mm256_slli_epi64(spread(c), 2)));
}

// One plane: lane g of y0, y1, y2 holds bits 64g .. 64g+63 of classes 0, 1, 2,
// which make up output bits 192g .. 192g+191, words out[3g .. 3g+2].
inline void interleave(__m256i y0, __m256i y1, __m256i y2, u64* out) {
    const __m256i low22 = splat(0x3FFFFF);
    auto low = [&](__m256i x, int shift) { return _mm256_and_si256(_mm256_srli_epi64(x, shift), low22); };
    // Word 3g+k starts with class k: bit 64 is 3*21 + 1, bit 128 is 3*42 + 2.
    const __m256i w0 = weave(low(y0, 0), low(y1, 0), low(y2, 0));
    const __m256i w1 = weave(low(y1, 21), low(y2, 21), low(y0, 22));
    const __m256i w2 = weave(_mm256_srli_epi64(y2, 42), _mm256_srli_epi64(y0, 43), _mm256_srli_epi64(y1, 43));
    // Lane g of w_k is word 3g+k; transpose into words 0..3, 4..7, 8..11.
    const __m256i p0 = _mm256_permute4x64_epi64(w0, 0x6C);  // lanes 0 3 2 1
    const __m256i p1 = _mm256_permute4x64_epi64(w1, 0xB1);  // lanes 1 0 3 2
    const __m256i p2 = _mm256_permute4x64_epi64(w2, 0xC6);  // lanes 2 1 0 3
    auto put = [&](u64* p, __m256i x) { _mm256_storeu_si256(reinterpret_cast<__m256i*>(p), x); };
    put(out, _mm256_blend_epi32(_mm256_blend_epi32(p0, p1, 0x0C), p2, 0x30));
    put(out + 4, _mm256_blend_epi32(_mm256_blend_epi32(p1, p2, 0x0C), p0, 0x30));
    put(out + 8, _mm256_blend_epi32(_mm256_blend_epi32(p2, p0, 0x0C), p1, 0x30));
}

// A term of one class: rho's planes, advanced to the whole words of its shift
// and swapped when the term is negative, plus the rest of the shift.
struct Term {
    const u64* lo;
    const u64* hi;
    __m128i right, left;
};

// out <- rho(z^3) z^(-e). Both are zero from trit d on, and `vectors` groups of
// 12 output words cover d trits.
void frobenius_step(int d, int vectors, const Trits& rho, Trits& out, int e) {
    static constexpr int SIGN[6] = {+1, -1, -1, +1, -1, +1};
    const int64 offset[6] = {0, d, d - 1, 2 * int64(d), 2 * int64(d) - 1, 2 * int64(d) - 2};
    Term terms[3][3];
    int count[3] = {0, 0, 0};
    for (int t = 0; t < 6; ++t) {
        const int64 position = offset[t] + e;
        const int j = static_cast<int>((3 - position % 3) % 3);  // j + position == 0 mod 3
        const int64 shift = (j + position) / 3;
        const u64* lo = rho.lo.data() + shift / 64;
        const u64* hi = rho.hi.data() + shift / 64;
        if (SIGN[t] < 0) swap(lo, hi);
        const int bits = static_cast<int>(shift % 64);
        terms[j][count[j]++] = {lo, hi, _mm_cvtsi32_si128(bits), _mm_cvtsi32_si128(64 - bits)};
    }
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
    out.clear_from(d);

    // The fold formula needs m >= 1, and z^(-e) wraps U[0] and U[1] around the
    // ends: z^(-1) = -1 - z^(d-1) and z^(-2) = 1 - z^(d-2) + z^(d-1). So those
    // two are computed directly and patched in.
    auto S = [&](int64 p) { return p % 3 == 0 ? rho.get(p / 3) : 0; };
    const int u0 = mod3(S(0) - S(d) + S(2 * d - 1) + S(2 * d));
    const int u1 = mod3(-S(d + 1) - S(d) + S(2 * d + 1) - S(2 * d) + S(2 * d - 1));
    if (e == 0) {
        out.set(0, u0);
    } else if (e == 1) {
        out.set(0, mod3(out.get(0) - u0));
        out.set(d - 1, mod3(-u0));
    } else {
        out.set(0, mod3(out.get(0) + u0 - u1));
        out.set(d - 2, mod3(-u0));
        out.set(d - 1, mod3(u0 - u1));
    }
}

Trits z_inverse_power(int d, int64 m) {
    const int vectors = ((d + 63) / 64 + 11) / 12;
    // The shifted reads run up to a few words past trit d.
    const size_t words = 12 * size_t(vectors) + 16;
    Trits rho(words), next(words);
    rho.set(0, 1);
    vector<int> digits;
    for (; m > 0; m /= 3) digits.push_back(static_cast<int>(m % 3));
    for (int i = static_cast<int>(digits.size()) - 1; i >= 0; --i) {
        frobenius_step(d, vectors, rho, next, digits[i]);
        swap(rho, next);
    }
    return rho;
}

// ---- Conversions.

Trits parse_colors(const char* c, int n) {
    Trits t(n / 64 + 2);
    int i = 0;
    for (; i + 64 <= n; i += 64) {
        u64 red = 0, green = 0;
        for (int half = 0; half < 2; ++half) {
            const __m256i x = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(c + i + 32 * half));
            red |= u64(u32(_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_set1_epi8('R'))))) << (32 * half);
            green |= u64(u32(_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_set1_epi8('G'))))) << (32 * half);
        }
        t.lo[i / 64] = red;
        t.hi[i / 64] = green;
    }
    for (; i < n; ++i) t.set(i, c[i] == 'R' ? 1 : c[i] == 'G' ? 2 : 0);
    return t;
}

// 32 trits to 32 bytes of 0, 1, 2.
inline __m256i trit_bytes(u32 lo, u32 hi) {
    const __m256i which_byte = _mm256_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
                                                2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3);
    const __m256i which_bit = splat(0x8040201008040201);
    auto flags = [&](u32 x) {  // 0xFF where the bit is set
        const __m256i spread = _mm256_shuffle_epi8(_mm256_set1_epi32(static_cast<int>(x)), which_byte);
        return _mm256_cmpeq_epi8(_mm256_and_si256(spread, which_bit), which_bit);
    };
    return _mm256_or_si256(_mm256_and_si256(flags(lo), _mm256_set1_epi8(1)),
                           _mm256_and_si256(flags(hi), _mm256_set1_epi8(2)));
}

// out[i] = trit offset + i of t, for 0 <= i < count.
void expand(const Trits& t, int64 offset, int64 count, u32* out) {
    int64 i = 0;
    for (; i + 64 <= count; i += 64) {
        const u64 lo = bits_at(t.lo, offset + i), hi = bits_at(t.hi, offset + i);
        for (int half = 0; half < 2; ++half) {
            const __m256i bytes = trit_bytes(static_cast<u32>(lo >> (32 * half)), static_cast<u32>(hi >> (32 * half)));
            const __m128i low = _mm256_castsi256_si128(bytes), high = _mm256_extracti128_si256(bytes, 1);
            __m256i* p = reinterpret_cast<__m256i*>(out + i + 32 * half);
            _mm256_storeu_si256(p, _mm256_cvtepu8_epi32(low));
            _mm256_storeu_si256(p + 1, _mm256_cvtepu8_epi32(_mm_srli_si128(low, 8)));
            _mm256_storeu_si256(p + 2, _mm256_cvtepu8_epi32(high));
            _mm256_storeu_si256(p + 3, _mm256_cvtepu8_epi32(_mm_srli_si128(high, 8)));
        }
    }
    for (; i < count; ++i) out[i] = t.get(offset + i);
}

constexpr char SYMBOL[] = {'W', 'R', 'G'};

// Maps bytes 0, 1, 2 to their colors.
inline __m256i symbols(__m256i trits) {
    const __m256i table = _mm256_setr_epi8('W', 'R', 'G', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                           'W', 'R', 'G', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    return _mm256_shuffle_epi8(table, trits);
}

// out[i] = color of trit offset + i of t, for 0 <= i < count.
void to_colors(const Trits& t, int64 offset, int64 count, char* out) {
    int64 i = 0;
    for (; i + 32 <= count; i += 32) {
        const u32 lo = static_cast<u32>(bits_at(t.lo, offset + i)), hi = static_cast<u32>(bits_at(t.hi, offset + i));
        _mm256_storeu_si256(reinterpret_cast<__m256i*>(out + i), symbols(trit_bytes(lo, hi)));
    }
    for (; i < count; ++i) out[i] = SYMBOL[t.get(offset + i)];
}

// out[j] = color of c[-j] mod 3 for 0 <= j < count, where c[-j] is in
// [0, 2 MOD) and exact.
void to_colors(const u32* c, int count, char* out) {
    const __m256i mod = _mm256_set1_epi32(NTT::MOD);
    const __m256i magic = _mm256_set1_epi32(static_cast<int>(0xAAAAAAABu));  // x / 3 = x * magic >> 33
    auto residues = [&](const u32* p) {  // eight values mod 3
        __m256i x = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(p));
        x = _mm256_min_epu32(x, _mm256_sub_epi32(x, mod));
        const __m256i q_even = _mm256_srli_epi64(_mm256_mul_epu32(x, magic), 33);
        const __m256i q_odd = _mm256_srli_epi64(_mm256_mul_epu32(_mm256_srli_epi64(x, 32), magic), 1);
        const __m256i q = _mm256_blend_epi32(q_even, q_odd, 0xAA);
        return _mm256_sub_epi32(x, _mm256_add_epi32(q, _mm256_slli_epi32(q, 1)));
    };
    const __m256i reverse = _mm256_setr_epi8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0,
                                             15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    int j = 0;
    for (; j + 32 <= count; j += 32) {
        const u32* p = c - j - 31;  // p[31 - i] = c[-(j + i)]
        const __m256i low = _mm256_packus_epi32(residues(p), residues(p + 8));
        const __m256i high = _mm256_packus_epi32(residues(p + 16), residues(p + 24));
        __m256i bytes = _mm256_permutevar8x32_epi32(_mm256_packus_epi16(low, high), _mm256_setr_epi32(0, 4, 1, 5, 2, 6, 3, 7));
        bytes = _mm256_permute2x128_si256(_mm256_shuffle_epi8(bytes, reverse), bytes, 0x01);
        _mm256_storeu_si256(reinterpret_cast<__m256i*>(out + j), symbols(bytes));
    }
    for (; j < count; ++j) {
        const u32 x = c[-j];
        out[j] = SYMBOL[(x >= NTT::MOD ? x - NTT::MOD : x) % 3];
    }
}

int main() {
    int n;
    int64 k;
    if (scanf("%d %lld ", &n, &k) != 2) return 1;
    string out(n, 'W');
    if (fread(out.data(), 1, n, stdin) != size_t(n)) return 1;

    // A lone cat only talks to itself, which never changes anything.
    if (n >= 2 && k >= 1) {
        const int d = n - 1;
        const Trits start = parse_colors(out.data(), n);

        // The first step: s[0] = -(v[0] + v[1]) and s[p] = -(s[p-1] + v[p+1])
        // up to p = d-1. From s[d] on it is the recurrence, reading s[p-d].
        Trits first(d / 64 + 2), second(d / 64 + 2);
        chain(start, 1, d, start.get(0), first);       // s[0 .. d-1]
        chain(first, 0, d, first.get(d - 1), second);  // s[d .. 2d-1]

        if (k == 1 || n <= 3) {
            // Cat i holds s[i] and cat 0 matches cat n-1. With three cats or
            // fewer, that state is fixed after one step.
            to_colors(first, 1, d - 1, out.data() + 1);
            out[0] = out[d] = SYMBOL[second.get(0)];
        } else {
            // Correlate a[j] = s[j+1], j < 2d-1, with ra = z^(-M), where
            // M = N - (d-1) = (k-2)n + 2.
            const Trits ra = z_inverse_power(d, (k - 2) * n + 2);
            int size = 16;
            while (size < 2 * d - 1) size *= 2;
            expand(first, 1, d - 1, NTT::buffer_a);
            expand(second, 0, d, NTT::buffer_a + d - 1);
            fill(NTT::buffer_a + 2 * d - 1, NTT::buffer_a + size, 0u);
            expand(ra, 0, d, NTT::buffer_b);
            fill(NTT::buffer_b + d, NTT::buffer_b + size, 0u);
            NTT::convolve(size);

            // Cats 1 .. n-1 are c[d-1 .. 2d-2], and c[p] sits at size - p.
            // Those sums are below 4d < MOD, so they come out exact.
            to_colors(NTT::buffer_a + size - (d - 1), d, out.data() + 1);
            out[0] = out[n - 1];
        }
    }
    out += '\n';
    fwrite(out.data(), 1, out.size(), stdout);
    return 0;
}
