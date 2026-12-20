"""Exact ordered-share certificate for comparisons against leaders.

Run with Python 3.11 or newer, with assertions enabled. Arguments are the
smallest and largest ballot counts to check, inclusive.
"""

from collections import Counter
from functools import cache
from math import comb, factorial, lcm, prod
import sys

assert __debug__


@cache
def partitions(size, maximum):
    if not size:
        return [()]
    return [(j,) + rest for j in range(min(size, maximum), 0, -1)
            for rest in partitions(size - j, j)]


@cache
def weight(a):
    return prod(factorial(v) for v in a)


@cache
def repeats(a):
    return weight(tuple(Counter(a).values()))


@cache
def falling(x, r):
    return prod(range(x-r+1, x+1)) if x >= r else 0


@cache
def occupancy(m, r, limit):
    """Number of length-r words on m names with all counts <= limit."""
    if r > m * limit:
        return 0
    if r <= limit:
        return m**r
    return sum(comb(r, j) * occupancy(m-1, r-j, limit)
               for j in range(limit+1))


@cache
def slope(m, n):
    """The integer m^(n-1) c_m."""
    total = n * m**n - sum(occupancy(m, n, h) for h in range(n))
    assert total % m == 0
    value, remainder = divmod(total - n * m**(n-1), m-1)
    assert remainder == 0
    return value


def differences(values):
    """Coefficients in the binomial polynomial basis, starting at index zero."""
    first = []
    while values:
        first.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return first


def scale_check(n):
    # Test (m+1)c_(m+1) >= m c_m for all integer m>=2.
    values = [slope(m+1, n)*m**(n-2) - slope(m, n)*(m+1)**(n-2)
              for m in range(2, 2*n+1)]
    row = differences(values)
    assert row[-1] == 0 and min(row) >= 0


def expand(values):
    """Ordinary coefficients after substituting 1+x."""
    return [sum(v * comb(j, r) for j, v in enumerate(values) if j >= r)
            for r in range(len(values))]


@cache
def core(n, k, tail):
    # The k leaders have weight 1+x. The next name has weight 1.
    # tail gives positive exponents on a fixed list of outside names.
    size = n - sum(tail)
    largest = max(tail, default=0)
    derivative = [0] * (size + 1)
    loss = [0] * (size + 1)
    unit = factorial(n)*lcm(*range(1,n+1))**2
    for d in range(size+1):
        r = size - d
        top = max(d, largest)
        # If a leader beats top outright both quantities vanish.
        for counts in partitions(r, top):
            if len(counts) > k:
                continue
            tied = (top == d) + tail.count(top) + counts.count(top)
            denom = factorial(d)*weight(tail)*weight(counts)*tied
            assert unit % denom == 0
            ways = falling(k, len(counts)) // repeats(counts)
            v = unit // denom * ways
            loss[r] += v*((k+1)*(top == d) + tail.count(top))
            if top == d:
                derivative[r] += v*d
                if r:
                    assert (v*r) % k == 0
                    derivative[r-1] -= v*r // k
    assert derivative[-1] == 0
    return expand(derivative), expand(loss)


@cache
def forms(n, k, tail):
    # Multiply the derivative by the sum k+1+kx+sum(y).
    derivative, loss = core(n, k, tail)
    result = [(k+1)*v for v in derivative]
    for j in range(len(result)-1):
        result[j+1] += k*derivative[j]
    for value, multiplicity in Counter(tail).items():
        b = list(tail)
        b.remove(value)
        if value > 1:
            b.append(value-1)
        smaller = tuple(sorted(b, reverse=True))
        row = core(n, k, smaller)[0]
        assert row[-1] == 0
        for j in range(len(result)):
            result[j] += multiplicity*row[j]
    return result, loss


@cache
def multipliers(n, m, r):
    # r additional outside labels, beyond those in the monomial.
    weights = [comb(r,j)*(-1)**(r-j) for j in range(r+1)]
    return (sum(v*(m+j)**(n-1) for j,v in enumerate(weights)),
            sum(v*slope(m+j,n) for j,v in enumerate(weights)))


def tables(n, s):
    """One table per binomial degree in k-1 and degree in x."""
    out = {}
    for size in range(n+1):
        for a in partitions(size, size):
            r = s - len(a)
            if not 0 <= r < n:
                continue
            # Degree in k at most (n-size) + (n-1-r).
            bound = 2*n-1-r-size
            rows = []
            for k in range(1,bound+3):
                v,w = multipliers(n,k+1+len(a),r)
                A,B = forms(n,k,a)
                row = [v*x-w*y for x,y in zip(A,B)]
                rows.append(row)
            for exponent, samples in enumerate(zip(*rows)):
                coeff = differences(list(samples))
                assert coeff[-1] == 0
                for degree,value in enumerate(coeff):
                    if value:
                        assert value % repeats(a) == 0
                        out.setdefault((degree,exponent),{})[a] = value // repeats(a)
    return out


@cache
def strip(a, h):
    r = a.count(h)
    return a[:len(a)-r], len(a)-r, r


def certify(poly, slots):
    """Prove nonnegativity on all cap vectors, using integer bounds."""
    constant = poly.get((),0)
    assert constant >= 0, (constant,slots)
    # At most (slots)_len(a) distinct assignments, and at least zero.
    if constant + sum(v*falling(slots,len(a)) for a,v in poly.items()
                      if v < 0) >= 0:
        return 1
    h = min(a[-1] for a in poly if a)
    nodes = 1
    # When none of the caps reach h only the constant survives.
    for eligible in range(1,slots+1):
        reduced = Counter()
        for a,v in poly.items():
            if len(a) > eligible:
                continue
            rest,t,r = strip(a,h)
            reduced[rest] += v*falling(eligible-t,r)
        nodes += certify({a:v for a,v in reduced.items() if v},eligible)
    return nodes


def check(n):
    assert n >= 2
    scale_check(n)
    total = nodes = 0
    for s in range(2*n):
        for key,poly in tables(n,s).items():
            try:
                nodes += certify(poly, s)
            except AssertionError as exc:
                raise AssertionError((n,s,key)) from exc
            total += 1
    for f in (forms,core,multipliers,strip,occupancy):
        f.cache_clear()
    print(f"n={n} scale and leader checks passed, {total} tables, {nodes} nodes",
          flush=True)


if __name__ == "__main__":
    lo,hi = map(int,sys.argv[1:]) if len(sys.argv)>1 else (5,26)
    for n in range(lo,hi+1):
        check(n)

