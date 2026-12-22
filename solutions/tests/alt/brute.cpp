#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using u64 = uint64_t;

// Reference solution for the alternative (line) problem: simulate the talks
// literally, O(n*k). There is no talk between the nth cat and the 1st.
// For small n (state fits in 3^n <= ~10^6) huge k is handled by detecting the
// cycle of the step map and simulating only k mod period extra steps.

int main()
{
    ios::sync_with_stdio(0);
    cin.tie(0);
    int n;
    ll k;
    string col;
    cin >> n >> k >> col;
    vector<int> v(n);
    for (int i = 0; i < n; i++)
        v[i] = col[i] == 'W' ? 0 : col[i] == 'R' ? 1 : 2;

    auto step = [&]()
    {
        for (int i = 0; i + 1 < n; i++)
        {
            int j = i + 1;
            int c = (6 - v[i] - v[j]) % 3;
            v[i] = v[j] = c;
        }
    };
    auto code = [&]()
    {
        u64 h = 0;
        for (int x : v)
            h = h * 3 + x;
        return h;
    };

    ll t = 0;
    if (n <= 13)
    {
        unordered_map<u64, ll> seen;
        while (t < k)
        {
            auto [it, fresh] = seen.emplace(code(), t);
            if (!fresh)
            {
                ll period = t - it->second;
                t = k - (k - t) % period;
                break;
            }
            step();
            t++;
        }
    }
    for (; t < k; t++)
        step();

    string out(n, ' ');
    for (int i = 0; i < n; i++)
        out[i] = "WRG"[v[i]];
    cout << out << "\n";
}
