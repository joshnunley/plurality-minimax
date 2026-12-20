"""Check the appended rows of §11 against the Lean definitions, exactly.

Independent of the occupancy counts, slope(), expand() and differences()
in the paper's program. Integers only. Run on a single sample size with
    python3 packed_interface.py 5
or check all 96 sizes via verify.py. See VERIFY.md for the trust boundary.
"""
from functools import cache
from math import comb, lcm
import sys

import packed


def require(actual, expected, *where):
    if actual != expected:
        raise ValueError(f"{where}: got {actual}, expected {expected}")


def direct(n):
    L = lcm(*range(1, n + 1))
    choose = [[comb(t, a) for a in range(t + 1)] for t in range(n + 1)]

    @cache
    def W(k, t, e, r):
        # W = L * t! * Table.U k t e r (VoteTableMoment).
        # The t=0 branch is the tie weight. At k>t no new tie is possible.
        if t == 0 or k > t:
            v, rem = divmod(L, e + 1)
            require(rem, 0, "tie divisor", k, t, e, r)
            return v * r**t
        if r == 0 or t > k*r:
            return 0
        row = choose[t-1]
        return r * sum(row[a] * W(k, t-1-a, e + (a+1 == k), r-1)
                       for a in range(k))

    def coefficients(r):
        # Indices are [power of z][power of x]. No formal division by x.
        # D = L * Table.v / x, A = L * Table.diff. See VoteTableRun.
        D = [[0]*(n+2) for j in range(n+2)]
        A = [[0]*(n+2) for j in range(n+2)]
        for k in range(1, n+1):
            for h in range(min(k, n-k)+1):
                rest = n-k-h
                b = choose[n][k]*choose[n-k][h]
                for j in range(min(rest, k)+1):
                    # L times [z^j] Table.coef n k h r z (VoteTableOuter).
                    c = b * choose[rest][j] * W(k, rest-j, (h == k)+(j == k), r)
                    D[j][h] += k*c
                    if h:
                        D[j][h-1] -= h*c
                    A[j][k] += c
                    A[j][h] -= c
        # Table.base n r = Table.v n r 1 1, with no L in the base.
        base, rem = divmod(sum(map(sum, D)), L)
        require(rem, 0, "base", n, r)
        # Independent formation of (L/x) * slack. Here S=x+(r+1)+z.
        scale = (r+3)**(n-1)
        for j in range(n+2):
            row = []
            for i in range(n+2-j):
                power = (0 if i+j > n else
                         choose[n][j]*choose[n-j][i]*(r+1)**(n-i-j))
                times_S = (r+1)*D[j][i] + (D[j][i-1] if i else 0) + (D[j-1][i] if j else 0)
                value = scale*times_S - base*(L*power-A[j][i])
                if i+j == n+1:
                    require(value, 0, "degree overflow", n, r, i, j)
                else:
                    row.append(value)
            if j <= n:
                yield row
    return coefficients


def translate(row, n):
    # Horner at x=1+y. Independent of packed.expand's binomial transform.
    out = [0]*(n+1)
    for k, a in enumerate(reversed(row)):
        for i in range(k, 0, -1):
            out[i] += out[i-1]
        out[0] += a
    return out


def compare(n):
    if not 5 <= n <= 100 or not __debug__:
        raise ValueError("Use 5..100 and enable Python assertions")
    coefficients = direct(n)
    entries = 0
    for r in range(2*n+2):
        # packed.table first emits n+1 entries of the separate z=0 branch.
        src = iter(packed.table(n, r+2))
        for _ in range(n+1):
            next(src)
        prefix = [0]*(n+1)
        for h, row in enumerate(coefficients(r)):
            for i, a in enumerate(translate(row, n)):
                prefix[i] += a
                v = next(src)
                if v != prefix[i]:
                    require(v, prefix[i], "partialRow", n, r, i, h)
                entries += 1
        require(next(src, None), None, "extra row", n, r)
    require(entries, (2*n+2)*(n+1)**2, "entry count", n)
    print(n, entries, flush=True)


if __name__ == "__main__":
    compare(int(sys.argv[1]))
