"""Check both repeated-size choices by direct radical bounds.

Python 3.10+ without -O. This test deals only with complete multipartite
graphs. It makes no use of the analytic approximation in the draft.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, isqrt

from search import prediction


def interval(parts):
    # First count all triples by the sizes of their vertices' parts.
    # For equal sizes subtract triples inside a single part.
    n = sum(parts)
    freq = Counter(parts)
    lo = hi = 0
    scale = 10**15
    for triple in combinations_with_replacement(sorted(freq), 3):
        ways = 1
        for size, k in Counter(triple).items():
            ways *= comb(size * freq[size], k)
            if k == 3:
                ways -= freq[size] * comb(size, 3)
        sq = sum((n - size) ** 2 for size in triple)
        root = isqrt(sq * scale**2)
        lo += ways * root
        hi += ways * (root + 1)
    return lo, hi


def transfer(parts, p):
    a = list(parts)
    a.remove(p)
    a.remove(p)
    return tuple(sorted(x for x in a + [p - 1, p + 1] if x))


if __name__ == "__main__":
    wins = Counter()
    for r in range(4, 18):
        for t in range(2, r - 1):
            for q in range(1, 18):
                balanced = [q] * (r - t) + [q + 1] * t
                small = transfer(balanced, q)
                large = transfer(balanced, q + 1)
                a, b = interval(small), interval(large)
                assert a[0] > b[1] or b[0] > a[1], (q, r, t)
                actual = small if a[0] > b[1] else large
                assert actual == prediction(r * q + t, r), (q, r, t, actual)
                wins["small" if actual == small else "large"] += 1
    assert sum(wins.values()) == 1785
    print(f"PASS. Compared 1785 pairs of moves, small wins {wins['small']}, "
          f"large wins {wins['large']}.")
