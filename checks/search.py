"""Degree-bounded search for the triplet Sombor runner-up, adapted from our earlier checks.
Python 3.10+ without -O. All score comparisons use exact integer bounds.
"""

from collections import Counter
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O so that all checks are active.")

S = 10**14


def parts(n, r, small=1):
    if n == 0:
        yield ()
    elif r:
        for i in range(small, n + 1):
            for rest in parts(n - i, r - 1, i):
                yield (i,) + rest


def score(d, edge):
    # Exact coefficients of distinct squarefree radicals.
    total = Counter()
    for a, b, c in combinations(range(len(d)), 3):
        if edge(a, b) + edge(a, c) + edge(b, c) >= 2:
            x = d[a] ** 2 + d[b] ** 2 + d[c] ** 2
            q = max(i for i in range(1, isqrt(x) + 1) if x % (i * i) == 0)
            total[x // (q * q)] += q
    return total


def lo(t):
    return sum(isqrt(x * S * S) * v for x, v in t.items())


def hi(t):
    return lo(t) + sum(t.values())


def mult(p):
    n = sum(p)
    names = [j for j, k in enumerate(p) for _ in range(k)]
    d = tuple(n - p[i] for i in names)
    return score(d, lambda i, j: names[i] != names[j])


def one_moves(p):
    for i, j in product(range(len(p)), repeat=2):
        if i == j:
            continue
        sizes = list(p)
        sizes[i] -= 1
        sizes[j] += 1
        q = tuple(sorted(x for x in sizes if x))
        if q != p:
            yield q


def candidate(n, r):
    p = tuple(sorted([n // r + (i < n % r) for i in range(r)]))
    choices = {q: mult(q) for q in set(one_moves(p))}
    second = max(choices, key=lambda q: lo(choices[q]))
    assert all(
        v == choices[second] or hi(v) < lo(choices[second]) for v in choices.values()
    )
    return p, second, mult(p), choices[second]


def degree_lists(n, r, cut):
    # By Erdos degree domination each sorted d is bounded componentwise by
    # a complete multipartite sequence with at most r nonempty parts.
    # m <= sum(f(d))/3 and Q <= sum(f(d)*d*d). Cauchy gives F^2 <= m Q.
    f = [d * (2 * n - 3 - d) // 2 for d in range(n)]
    seen = set()

    def visit(d, last):
        m = sum(f[x] for x in d) // 3
        q = sum(f[x] * x * x for x in d)
        if m * q * S * S < cut**2:
            return
        if sum(d) % 2 == 0 and d not in seen:
            seen.add(d)
            yield d
        # Starting from sorted high to low, reduce entries right to left,
        # without disturbing the order. The upper bound can only fall.
        for j in range(last, -1, -1):
            if d[j] > (d[j + 1] if j + 1 < n else 0):
                yield from visit(d[:j] + (d[j] - 1,) + d[j + 1 :], j)

    for p in parts(n, r):
        top = tuple(n - x for x in p for _ in range(x))
        yield from visit(top, n - 1)


def graphs(d, r):
    n = len(d)
    row = [0] * n
    left = list(d)

    def clique(mask, k):
        if k == 1:
            return mask != 0
        while mask.bit_count() >= k:
            bit = mask & -mask
            mask -= bit
            if clique(mask & row[bit.bit_length() - 1], k - 1):
                return True
        return False

    def assign(i):
        if i == n:
            yield tuple(row)
            return
        if not left[i]:
            yield from assign(i + 1)
            return
        classes = {}
        for j in range(i + 1, n):
            # Adding edge i-j completes a forbidden clique iff i and j
            # have (r-1) mutually adjacent earlier neighbours.
            if left[j] and not clique(row[i] & row[j], r - 1):
                classes.setdefault((row[j], left[j]), []).append(j)
        if sum(map(len, classes.values())) < left[i]:
            return
        # Within each class vertices can be interchanged. It suffices to
        # select the first z for every feasible number z of neighbours.
        groups = list(classes.values())
        for ns in product(*(range(min(len(g), left[i]) + 1) for g in groups)):
            if sum(ns) != left[i]:
                continue
            add = [j for g, count in zip(groups, ns) for j in g[:count]]
            for j in add:
                left[j] -= 1
                row[i] |= 1 << j
                row[j] |= 1 << i
            # Each remaining degree must fit among the other unfinished
            # vertices. If not, there is no completion of this branch.
            if max(left[i + 1 :]) < n - i - 1:
                yield from assign(i + 1)
            for j in add:
                left[j] += 1
                row[i] ^= 1 << j
                row[j] ^= 1 << i

    yield from assign(0)


def shape(rows):
    # A complete multipartite graph has identical neighbourhoods on each
    # class and degree n minus its class size at every vertex.
    classes = Counter(rows)
    if all(x.bit_count() + k == len(rows) for x, k in classes.items()):
        return tuple(sorted(classes.values()))
    return "other"


def certify(n, r):
    p, second, a, b = candidate(n, r)
    outcomes = set()
    nseq = ntested = 0
    winner = False
    for d in degree_lists(n, r, lo(b)):
        nseq += 1
        for rows in graphs(d, r):
            ntested += 1
            assert tuple(x.bit_count() for x in rows) == d
            t = score(d, lambda i, j, rows=rows: (rows[i] >> j) & 1)
            if t == a:
                assert shape(rows) == p
                winner = True
            elif t == b:
                outcomes.add(shape(rows))
            else:
                assert hi(t) < lo(b), (n, r, rows, t, b)
    assert winner and second in outcomes and lo(a) > hi(b)
    if (n, r) == (3, 2):
        assert outcomes == {"other", (3,)}
    else:
        assert outcomes == {second}, (n, r, second, outcomes)
    if n >= 4:
        # Strictly exceed 2 sqrt(3) n(n-2) / 9.
        loss = lo(a) - hi(b)
        assert 27 * loss**2 > 4 * (n * (n-2) * S)**2
    return second, nseq, ntested


def prediction(n, r):
    q, t = divmod(n, r)
    if r == 2:
        return (q - 1, q + t + 1) if q > 1 else (3,)
    sizes = [q] * (r - t) + [q + 1] * t
    large = r - t == 1 or (t >= 2 and (
        (r == 4 and q >= 2) or (r == 5 and q >= 3) or (r == 6 and q >= t + 4)
    ))
    p = q + int(large)
    sizes.remove(p)
    sizes.remove(p)
    return tuple(sorted(x for x in sizes + [p - 1, p + 1] if x))


if __name__ == "__main__":
    pairs = 0
    for n in range(3, 18):
        for r in range(2, n + 1):
            actual, sequences, tested = certify(n, r)
            assert actual == prediction(n, r), (n, r, actual)
            print(f"{n=}, {r=}, {actual=}, {sequences=}, {tested=}")
            pairs += 1
    assert pairs == 135
    print("PASS. All 135 pairs through n=17, including the tie at (3,2).")
