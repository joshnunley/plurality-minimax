"""Exact finite sanity checks of the transfer calculation without computing pivot derivatives of wins.

Independently compute the win Hessian by filling in zero, one or two ballots.
Check the mixed bound for every eligible pair, the stronger asymmetric form,
and the regret derivatives against direct count enumeration.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def counts(n, m):
    if m == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for y in counts(n-i, m-1):
                yield (i,)+y


def enumerate_counts(p, n):
    for y in counts(n, len(p)):
        yield y, factorial(n)*prod(t**i/factorial(i) for t, i in zip(p, y))


def check(weights, n):
    p = [Q(v, sum(weights)) for v in weights]
    m = len(p)
    names = range(m)
    zero = lambda: [[Q(0) for j in names] for i in names]
    win = [Q(0) for i in names]
    first = zero()
    second = [zero() for h in names]
    K, J = zero(), zero()
    dK, dJ = [zero() for h in names], [zero() for h in names]

    # Directly differentiate Q_h as a homogeneous degree-n polynomial.
    for r in (0, 1, 2):
        for y, mass in enumerate_counts(p, n-r):
            for ballot in product(names, repeat=r):
                v = [y[i]+ballot.count(i) for i in names]
                t = max(v)
                w = mass/v.count(t)
                for h in names:
                    if v[h] != t:
                        continue
                    if r == 0:
                        win[h] += w
                    if r == 1:
                        first[h][ballot[0]] += n*w
                    if r == 2:
                        second[h][ballot[0]][ballot[1]] += n*(n-1)*w

    # Pivots and their derivatives in each direction e_h - uniform.
    for y, mass in enumerate_counts(p, n-1):
        t = max(y)
        u = y.count(t)
        mean = sum(y[j]/p[j] for j in names)/m
        for a, j in product(names, repeat=2):
            if a == j or y[j] != t or y[a] < t-1:
                continue
            if y[a] == t:
                w = mass/u
                K[a][j] += w
                for h in names:
                    dK[h][a][j] += w*(y[h]/p[h]-mean)
            else:
                w = mass/(u*(u+1)*p[j])
                J[a][j] += w
                for h in names:
                    dJ[h][a][j] += w*(y[h]/p[h]-mean-((h == j)-Q(1,m))/p[j])
    assert K == list(map(list, zip(*K))) and J == list(map(list, zip(*J)))
    lower = (n-1)//m
    checks = 0
    for h in names:
        donors = [a for a in names if a != h and p[a] >= p[h]]
        for a, b in product(donors, repeat=2):
            one = first[h][h]-first[h][a]
            H = second[h]
            two = H[h][h]-H[a][h]-H[h][b]+H[a][b]
            assert two >= lower*(1/p[h]-1/p[b])*one+n*(J[h][a]-J[h][b])
            assert two >= 0
            checks += 1
        if p[h] != min(p):
            continue
        v = [int(j == h)-Q(1,m) for j in names]
        i = max((k for k in names if k != h), key=p.__getitem__)
        g = [sum(v[a]*first[j][a] for a in names) for j in names]
        H = [sum(v[a]*v[b]*second[j][a][b] for a,b in product(names, repeat=2)) for j in names]
        targets = [a+Q(1,7)*(j == i) for j,a in enumerate(p)]
        rho = v[i]-sum(v[j]*win[j]+targets[j]*g[j] for j in names)
        curv = -sum(2*v[j]*g[j]+targets[j]*H[j] for j in names)
        P = [K[h][j]+(p[j]-(p[j]-p[h])/m)*J[h][j] for j in names]
        DP = [dK[h][h][j]+(p[j]-(p[j]-p[h])/m)*dJ[h][h][j] for j in names]
        pairs = [(a,b) for a,b in product(names, repeat=2) if a < b and h not in (a,b)]
        def background(A):
            return sum(((targets[j]-targets[a])*(p[j]-p[a])*A[j][a]
                        for j,a in pairs), Q(0))/m
        assert g[h] == n*sum(P)
        assert H[h] == n*sum(DP)
        assert rho == n*(sum((targets[j]-targets[h])*P[j] for j in names)-background(J))-win[h]
        assert curv == n*(sum((targets[j]-targets[h])*DP[j] for j in names)
                          -2*sum(P)-background(dJ[h]))
    return checks


if __name__ == "__main__":
    nchecks = nprofiles = 0
    for w in ((1,1), (3,1), (3,2,1), (4,2,2), (1,1,1,1),
              (9,5,3,1), (7,4,4,3,2), (3,3,2,1,1)):
        for n in range(2,16 if len(w)<5 else 11):
            nchecks += check(w, n)
            nprofiles += 1
    print("profiles and sample sizes:", nprofiles)
    print("ordered mixed derivative comparisons:", nchecks)
    print("all checks passed")
