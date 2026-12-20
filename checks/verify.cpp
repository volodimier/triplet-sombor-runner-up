// Exhaustive check of all labelled simple graphs on 3 to 7 vertices.
// g++ -std=c++17 -O3 -Wall -Wextra verify.cpp -o verify && ./verify
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
using ll = int64_t;
using Adj = vector<unsigned>;
constexpr ll unit = 1000000000000LL;
constexpr int limit = 3 * 6 * 6 + 1;
array<ll, limit> roots;

struct Score {
    ll lo = 0, hi = 0;
    array<int, limit> histogram{};
};

Score evaluate(const Adj& adj) {
    const int n = int(adj.size());
    int square[7];
    for (int i = 0; i < n; ++i) {
        int d = __builtin_popcount(adj[i]);
        square[i] = d * d;
    }
    Score s;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            for (int k = 0; k < j; ++k) {
                unsigned edges = ((adj[i] >> j) & 1) + ((adj[i] >> k) & 1)
                               + ((adj[j] >> k) & 1);
                if (edges < 2) continue;
                int a = square[i] + square[j] + square[k];
                ++s.histogram[a];
                s.lo += roots[a];
                s.hi += roots[a] + 1;
            }
    return s;
}

// Determine the smallest admissible r, with a floor at 2.
int minimum_r(const Adj& adj) {
    int r = 2;
    for (unsigned t = 1; t < (1u << adj.size()); ++t) {
        int size = __builtin_popcount(t);
        if (size <= r) continue;
        bool clique = true;
        for (unsigned u = t; u && clique; u &= u - 1) {
            int i = __builtin_ctz(u);
            clique = (adj[i] & t) == (t ^ (1u << i));
        }
        if (clique) r = size;
    }
    return r;
}

unsigned factorial(unsigned k) {
    return k > 1 ? k * factorial(k - 1) : 1;
}

struct Expected {
    Score score;
    unsigned ways;
};

Expected multipartite(vector<int> parts) {
    vector<int> color;
    map<int, int> counts;
    unsigned divisor = 1;
    for (int i = 0; i < int(parts.size()); ++i) {
        int size = parts[i];
        if (!size) continue;
        color.insert(color.end(), size, i);
        divisor *= factorial(size) * (++counts[size]);
    }
    Adj rows(color.size());
    for (int i = 0; i < int(color.size()); ++i)
        for (int j = 0; j < int(color.size()); ++j)
            if (color[i] != color[j]) rows[i] |= 1u << j;
    return {evaluate(rows), factorial(color.size()) / divisor};
}

int main() {
    // Exact lower and upper bounds for every possible radical.
    for (int i = 0; i < limit; ++i) {
        ll a = 0, b = 20 * unit;
        while (b - a > 1) {
            ll x = (a + b) / 2;
            if ((__int128)x * x <= (__int128)i * unit * unit) a = x;
            else b = x;
        }
        roots[i] = a;
    }
    unsigned total = 0;
    for (int n = 3; n <= 7; ++n) {
        vector<pair<int, int>> edges;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j) edges.emplace_back(i, j);
        vector<Expected> first(n + 1), second(n + 1);
        vector<unsigned> first_count(n + 1), second_count(n + 1);
        for (int r = 2; r <= n; ++r) {
            vector<int> a(r, n / r);
            for (int i = r - n % r; i < r; ++i) ++a[i];
            first[r] = multipartite(a);
            // Through n=7 the smaller repeated size always wins if both repeat.
            int at = (r > 2 && a[0] != a[1]) ? 1 : 0;
            --a[at];
            ++a[at + 1];
            second[r] = multipartite(a);
            if (n == 3 && r == 2) second[r].ways += 3; // one-edge graphs
            assert(first[r].score.lo > second[r].score.hi);
        }

        Adj rows(n);
        for (unsigned m = 0; m < (1u << edges.size()); ++m) {
            // Consecutive Gray codes differ at the lowest set bit of m.
            if (m) {
                auto [i, j] = edges[__builtin_ctz(m)];
                rows[i] ^= 1u << j;
                rows[j] ^= 1u << i;
            }
            ++total;
            Score s = evaluate(rows);
            for (int r = minimum_r(rows); r <= n; ++r) {
                if (s.histogram == first[r].score.histogram) ++first_count[r];
                else if (s.histogram == second[r].score.histogram) ++second_count[r];
                else if (s.hi >= second[r].score.lo) {
                    cerr << "Unresolved graph n=" << n << " r=" << r << " m=" << m << '\n';
                    return 1;
                }
            }
        }
        for (int r = 2; r <= n; ++r) {
            // All labelings of each predicted graph have the same histogram.
            // Matching their counts excludes any additional graph with that score.
            assert(first_count[r] == first[r].ways);
            assert(second_count[r] == second[r].ways);
            cout << "n=" << n << " r=" << r << " winners=" << first_count[r]
                 << " runners-up=" << second_count[r] << '\n';
        }
    }
    assert(total == 2131016);
    cout << "PASS. " << total << " labelled graphs tested.\n";
}
