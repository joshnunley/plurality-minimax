"""Integer coefficient check for (5) of Section 10. Run with Python 3."""

from collections import Counter


class Polynomial(Counter):
    def __init__(self, value=0):
        super().__init__({(0, 0, 0): value} if isinstance(value, int) else value)

    def __add__(self, other):
        result = Polynomial(self)
        result.update(Polynomial(other))
        return result

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return (-1) * self + other

    def __mul__(self, other):
        result = Polynomial()
        for a, x in self.items():
            for b, y in Polynomial(other).items():
                result[tuple(i+j for i, j in zip(a, b))] += x*y
        return result

    __rmul__ = __mul__

    def __pow__(self, power):
        result = Polynomial(1)
        for _ in range(power):
            result = result * self
        return result


def check(row, h, g, l):
    k = l+h
    if row <= 3:
        a, b = 3*l*k*g, k**2
    else:
        a, b = 3*(h+1)*l*(k**2 - (k-g)**2), 2*k*(k-g)
    if row == 4:
        a = 3*(h+1)*l*k**2
    first = (a - 2*h*l*k**2 - b*(k+1))*(k+1)**2*(k+2)
    second = k**2*(k-g)*(k-g-1)*(2*(h+1)*l*(k+1) + (g+3)*(3*h+2)*(k+2))
    p = Polynomial(first+second)
    if any(value < 0 for value in p.values()):
        raise ArithmeticError(row, p)
    print(row, sum(value > 0 for value in p.values()), sum(p.values()))


if __name__ == "__main__":
    u, v, w = (Polynomial({a: 1}) for a in [(1,0,0), (0,1,0), (0,0,1)])
    print("row positive_coefficients coefficient_sum")
    check(1, 0, 1, 1)
    check(2, 0, 1, 2+w)
    check(3, 0, 2+v, 2+v+w)
    check(4, 1, 1, 1)
    check(5, 1+u, 1+v, 2+v+w)
    check(6, 2+u, 1+v, 1+v+w)
    check(7, 1+u, 2+v, 2+v+w)

