"""Finite inputs to the small-field tail reductions, using integers and rationals."""
from fractions import Fraction as Q
from math import comb


def ensure(test, *indices):
    if not test:
        raise ArithmeticError(indices)


def atom_cap(m, alpha):
    k = m - 1
    peak = max(comb(100,h)*k**(100-h) for h in range(101))
    y = alpha * Q(peak, m**100)
    x = Q(9,10)*Q(k,m)
    for t in [Q(1,2), Q(k,m)]:
        ensure(t**m <= x*(t-y), "endpoints", m, t)
    b = Q(1,m) + Q(64,1000)
    q = (1-b)/(k*b)
    ensure(k*sum(q**i for i in range(5)) >= 2*(1+alpha)*m*b, "five terms", m)
    return peak


def finite(m, n, alpha):
    # B_s counts words with s votes for the marked name. Thus the atom
    # in n-1 trials has numerator B_h (n-h)/(n k), by marking the last draw.
    k = m-1
    factor = 2*(1+alpha)
    B, tail = 1, 0
    far, ratio_count, far_count = True, 0, 0
    for h in range(n, n//m, -1):
        if 2*h < n:
            # The running AND covers *every* s with h < s <= n.
            # For 2*s>n the atom in n-s-1 trials is automatically zero.
            s = h+1
            if far and 2*s <= n:
                a = n-s-1
                far = n*comb(a,s-1)*(k-1)**(a-(s-1)) <= k**a
            if far:
                far_count += 1
            else:
                f, rem = divmod(B*(n-h), n*k)
                ensure(rem == 0, "erase", m, n, h)
                ensure(factor.numerator*m*f <= factor.denominator*k*tail,
                       "tail", m, n, h)
                ratio_count += 1
        tail += B
        B, rem = divmod(B*h*k, n-h+1)
        ensure(rem == 0, "binomial", m, n, h)
    ensure(ratio_count + far_count == (n-1)//2-n//m, "coverage", m,n)
    return ratio_count, far_count


if __name__ == "__main__":
    for m in range(3,33):
        a = Q(3,2) if m <= 9 else Q(17,10)
        peak = atom_cap(m,a)
        parts = [finite(m,n,a) for n in range(101,1024)]
        print(m, a, peak, *map(sum,zip(*parts)), flush=True)
