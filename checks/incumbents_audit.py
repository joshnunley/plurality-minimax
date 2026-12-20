"""Independent finite audit of row identities in Section 10.

Use only the Python standard library. The proof for arbitrary sizes uses
incumbents.py. This script checks the grouping on actual count distributions.
"""

from collections import defaultdict, Counter
from fractions import Fraction as Q
from functools import cache
from math import factorial as fact, prod


def counts(total, length):
    if length == 0:
        if total == 0:
            yield ()
    elif length == 1:
        yield (total,)
    else:
        for r in range(total+1):
            for t in counts(total-r, length-1):
                yield (r,) + t


def falling(k, g):
    return fact(k)//fact(k-g) if g <= k else 0


def validate(N, weights):
    x, a, b, *outs = map(Q, weights)
    assert x >= a == 1 > b > 0

    # Enumerate ordinary multinomial count vectors. No common factorial N!.
    def direct(p, swap):
        by_row = defaultdict(Q)
        for z in counts(N, len(p)):
            i, k, third = z[:3]
            if k != max(z) or k-i > 1:
                continue
            ties = z.count(k)
            w = prod(q**v/fact(v) for q, v in zip(p,z))
            w /= ties*(ties+1 if k > i else 1)
            by_row[k, k-i, k-third] += w
        return by_row

    rows = direct((x,a,b,*outs), False)
    other = direct((x,b,a,*outs), True)
    assert rows.keys() == other.keys()
    for key, mass in rows.items():
        assert other[key] == mass*b**key[2]

    # Each orientation includes its own priority factors through rows.
    terms = defaultdict(Q)
    for (k,e,i), mass in rows.items():
        for (l,f,j), prob in rows.items():
            if k < l or (k == l and e >= f) or i == j:
                continue
            terms[k,l,e,f,max(i,j),min(i,j)] += (
                mass*prob*(k-l+f-e)*(b**j-b**i))
    def moment(table):
        return sum((k-e)*p for (k,e,g),p in table.items())
    lhs = moment(rows)*sum(other.values())-moment(other)*sum(rows.values())
    assert lhs == sum(terms.values()) >= 0

    @cache
    def outside(k, r, tilt):
        if r < 0 or r > len(outs)*k:
            return Q(0)
        res = Q(0)
        for z in counts(r, len(outs)):
            if z and max(z) > k:
                continue
            v = prod(q**i/fact(i) for q,i in zip(outs,z))
            if tilt:
                t = z.count(k)
                v /= (t+1)*(t+2)
            res += v
        return res

    groups = {(l,2*N-3*(k+l)+1+g) for k,l,e,f,g,w in terms
              if w == 0 and e != f}
    checks = Counter()
    for l,C in sorted(groups):
        assert C >= 0
        M = Q(0)
        pieces = []
        for h in range(N+1):
            k = l+h
            r = N-3*k
            g = C-2*N+3*(k+l)-1
            if g < 1:
                continue
            if g > k:
                break
            prev = M
            W = outside(k,r,False)*outside(l,C-r,True)/6
            M = max(M,W)
            Z = (Q(falling(k,g),fact(k)**3*fact(l)**3)*x**(k+l-1)
                 *b**(k+l-g)*(1-b**g))
            rho = Q(falling(l,g),falling(k,g))
            A, B = (h+1)*l, max(0,h-1)*k
            D = rho*max(0,A-B)
            gain = (1-rho)*(A+2*B)
            U = Q(3*(h+1)*l*l,k+1)*(1-Q(falling(l-1,g),falling(k,g)))
            J = Q(2*h*l*l,k+1)
            mixed = terms.pop((k,l,0,1,g,0),0)+terms.pop((k,l,1,0,g,0),0)
            reserve = terms.pop((k+1,l,1,1,g+1,1),0)
            assert mixed >= Z*(gain*prev-D*W)
            assert reserve >= Z*U*M
            assert mixed+reserve >= Z*((U-D)*M+gain*prev)
            pieces.append((mixed+reserve, Z*(J*M+gain*prev)))
            checks["mixed"] += 1
            if mixed < 0:
                checks["negative_mixed"] += 1
        tail = Q(0)
        for term, bound in reversed(pieces):
            tail += term
            assert tail >= bound
    assert all(z >= 0 for z in terms.values())
    checks["remaining"] += len(terms)
    checks["profiles"] += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    cases = [((),36),((Q(1,3),),30),((1,2),22),((1,1,1),17),
             ((3,Q(1,5),2,1),13)]
    audit = Counter()
    for outs,bound in cases:
        for x,b in [(1,Q(1,2)),(Q(4,3),Q(4,5))]:
            for N in range(1,bound+1):
                audit += validate(N,(x,1,b,*outs))
        print(len(outs)+3,bound,dict(audit),flush=True)

