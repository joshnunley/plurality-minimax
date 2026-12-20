"""Exact test for the top two shares via concentrating all other shares."""

from math import comb, factorial, lcm
import sys

from leaders import differences, expand, occupancy, slope

assert __debug__


def table(n, k):
    """Return the coefficient list in Section 11. The weight of the first
    name is x, with k-1 tied names of weight one and a residual weight z.
    Q and M are the weighted probability and count moment for one tied
    name. F is the residual win weight. All three include S**n and unit.
    """
    R = k - 1
    Q = {}
    M = {}
    F = {}
    unit = lcm(*range(1, n + 1))
    for i in range(n + 1):
        for j in range(n + 1 - i):
            s = n - i - j
            if s < max(i, j) and i > j:
                continue
            v = comb(n, i) * comb(n - i, j)
            h = max(i, j)
            z = 1 + (i == j)
            cnt = occupancy(R, s, h)
            upper = R**s - cnt
            U = 0
            if h:
                for t in range(1, min(R, s // h) + 1):
                    ways = (
                        factorial(s)
                        * comb(R, t)
                        // (factorial(s - h * t) * factorial(h) ** t)
                    )
                    U += (
                        ways
                        * occupancy(R - t, s - h * t, h - 1)
                        * (unit // (z + t))
                        * t
                    )
            w = upper * unit + U
            a, b = divmod(w * v, R)
            assert not b
            Q[i, j] = a
            v1 = unit * sum(R**s - occupancy(R, s, g) for g in range(h, s)) * v
            a, b = divmod(v1, R)
            assert not b
            M[i, j] = a + h * Q[i, j]
            u = unit * R**s - w
            if j >= i:
                assert u % z == 0
                F[i, j] = v * (u // z)
    D = {(i, j): t - (i + 1) * Q.get((i + 1, j), 0) for (i, j), t in M.items()}
    # all D nonnegative
    assert min(D.values()) >= 0

    def coeff(i, j, c0, c1):
        Z = (k - 1) * D.get((i, j), 0) + D.get((i - 1, j), 0) + D.get((i, j - 1), 0)
        return c0 * Z - c1 * (k * Q.get((i, j), 0) + F.get((i, j), 0))

    f = slope(k, n)
    g = slope(k + 1, n)
    for branch in [0, 1]:
        p = [0] * (n + 1)
        for j in range(1 + (n if branch else 0)):
            m = k + branch
            V = expand(
                [
                    coeff(i, j, m ** (n - 1), f if not branch else g)
                    for i in range(n + 1)
                ]
            )
            p = [v + (p[l]) for l, v in enumerate(V)]
            if j == n or not branch:
                assert p[0] == 0
            yield from p


def check(n):
    # The two uniform slopes are compared at j and j+1.
    field = differences(
        [
            slope(j, n) * (j + 1) ** (n - 1) - slope(j + 1, n) * j ** (n - 1)
            for j in range(2, 2 * n + 2)
        ]
    )
    assert min(field) >= 0 and field[0] > 0 and field[-1] == 0
    nonzero = 0
    for j, row in enumerate(
        zip(*(table(n, k) for k in range(2, 2 * n + 4)), strict=True)
    ):
        d = differences(list(row))
        # j < n+1 belongs to the separate z=0 test. Otherwise
        # i = j % (n+1), h = j // (n+1)-1 index partialRow.
        # Orders 0..2*n supply FirstEntries. The last order is a diagnostic.
        assert len(d) == 2*n+2
        assert d[-1] == 0 and min(d) >= 0, (
            n,
            j // (n + 1) - 1,
            j % (n + 1),
            d.index(min(d)),
        )
        nonzero += sum(bool(v) for v in d)
    assert j + 1 == (n + 2) * (n + 1)
    print(n, nonzero, flush=True)


if __name__ == "__main__":
    lo, hi = map(int, sys.argv[1:])
    assert 5 <= lo <= hi
    for n in range(lo, hi + 1):
        check(n)
