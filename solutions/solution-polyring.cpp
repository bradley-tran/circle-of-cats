#include <bits/stdc++.h>
using namespace std;

using int64 = long long;

namespace NTT {
constexpr int MOD = 998244353;
constexpr int ROOT = 3;

int mod_pow(int a, int e) {
    int64 result = 1;
    while (e > 0) {
        if (e & 1) result = result * a % MOD;
        a = int64(a) * a % MOD;
        e >>= 1;
    }
    return static_cast<int>(result);
}

void transform(vector<int>& a, bool inverse) {
    const int n = static_cast<int>(a.size());
    static vector<int> rev;
    static vector<int> roots{0, 1};

    if (static_cast<int>(rev.size()) != n) {
        const int lg = __builtin_ctz(n);
        rev.resize(n);
        for (int i = 0; i < n; ++i) {
            rev[i] = (rev[i >> 1] >> 1) | ((i & 1) << (lg - 1));
        }
    }

    if (static_cast<int>(roots.size()) < n) {
        int k = __builtin_ctz(static_cast<int>(roots.size()));
        roots.resize(n);
        while ((1 << k) < n) {
            const int e = mod_pow(ROOT, (MOD - 1) >> (k + 1));
            for (int i = 1 << (k - 1); i < (1 << k); ++i) {
                roots[2 * i] = roots[i];
                roots[2 * i + 1] = int64(roots[i]) * e % MOD;
            }
            ++k;
        }
    }

    for (int i = 0; i < n; ++i) {
        if (i < rev[i]) swap(a[i], a[rev[i]]);
    }

    for (int len = 1; len < n; len <<= 1) {
        for (int i = 0; i < n; i += 2 * len) {
            for (int j = 0; j < len; ++j) {
                const int u = a[i + j];
                const int v = int64(a[i + j + len]) * roots[len + j] % MOD;
                int x = u + v;
                if (x >= MOD) x -= MOD;
                int y = u - v;
                if (y < 0) y += MOD;
                a[i + j] = x;
                a[i + j + len] = y;
            }
        }
    }

    if (inverse) {
        reverse(a.begin() + 1, a.end());
        const int inv_n = mod_pow(n, MOD - 2);
        for (int& x : a) x = int64(x) * inv_n % MOD;
    }
}

vector<int> convolution(const vector<int>& a, const vector<int>& b, bool square = false) {
    const int result_size = static_cast<int>(a.size() + b.size() - 1);
    if (min(a.size(), b.size()) <= 32) {
        vector<int> result(result_size, 0);
        for (int i = 0; i < static_cast<int>(a.size()); ++i) {
            for (int j = 0; j < static_cast<int>(b.size()); ++j) {
                result[i + j] = (result[i + j] + a[i] * b[j]) % 3;
            }
        }
        return result;
    }

    int size = 1;
    while (size < result_size) size <<= 1;

    vector<int> fa(size, 0);
    copy(a.begin(), a.end(), fa.begin());
    transform(fa, false);

    if (square) {
        for (int& x : fa) x = int64(x) * x % MOD;
    } else {
        vector<int> fb(size, 0);
        copy(b.begin(), b.end(), fb.begin());
        transform(fb, false);
        for (int i = 0; i < size; ++i) {
            fa[i] = int64(fa[i]) * fb[i] % MOD;
        }
    }

    transform(fa, true);
    fa.resize(result_size);

    // Every ordinary coefficient is at most 4(n-1), hence below MOD.
    // The NTT result is therefore the exact integer convolution.
    for (int& x : fa) x %= 3;
    return fa;
}
}  // namespace NTT

class PolynomialRing {
public:
    // Arithmetic in GF(3)[z] / (z^degree + z + 1).
    explicit PolynomialRing(int degree) : degree_(degree) {}

    vector<int> multiply(const vector<int>& a, const vector<int>& b) const {
        return reduce(NTT::convolution(a, b));
    }

    vector<int> square(const vector<int>& a) const {
        return reduce(NTT::convolution(a, a, true));
    }

    vector<int> cube(const vector<int>& a) const {
        // Frobenius in characteristic three:
        // (sum a_i z^i)^3 = sum a_i z^(3i).
        vector<int> result(3 * degree_ - 2, 0);
        for (int i = 0; i < degree_; ++i) result[3 * i] = a[i];
        return reduce(move(result));
    }

private:
    int degree_;

    vector<int> reduce(vector<int> a) const {
        if (static_cast<int>(a.size()) < degree_) a.resize(degree_, 0);

        // z^degree = -z - 1. Descending reduction also handles terms
        // created above degree_ by an earlier reduction.
        for (int i = static_cast<int>(a.size()) - 1; i >= degree_; --i) {
            const int coefficient = a[i] % 3;
            if (coefficient == 0) continue;
            a[i] = 0;

            int& constant_part = a[i - degree_];
            constant_part -= coefficient;
            if (constant_part < 0) constant_part += 3;

            int& linear_part = a[i - degree_ + 1];
            linear_part -= coefficient;
            if (linear_part < 0) linear_part += 3;
        }

        a.resize(degree_);
        return a;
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
        vector<int> encoded(color.begin(), color.end() - 1);
        encoded[0] = (3 - encoded[0]) % 3;

        // In this encoding one reverse sweep is multiplication by
        // t = -z-z^2 modulo z^(n-1)+z+1. This is t^(-1):
        //   even degree: 1,2,1,2,...,1,0
        //   odd degree:  0,2,1,2,...,1,2,2
        vector<int> inverse_t(degree, 0);
        inverse_t[0] = (degree % 2 == 0 ? 1 : 0);
        for (int i = 1; i + 1 < degree; ++i) {
            inverse_t[i] = (i % 2 == 1 ? 2 : 1);
        }
        inverse_t[degree - 1] = (degree % 2 == 1 ? 2 : 0);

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

        color[0] = (3 - encoded[0]) % 3;
        for (int i = 1; i < degree; ++i) color[i] = encoded[i];
        color[n - 1] = color[0];
    }

    static constexpr char SYMBOL[] = {'W', 'R', 'G'};
    for (int value : color) cout << SYMBOL[value];
    cout << '\n';
    return 0;
}
