"""Exact occupancy checks for the illustration in the guide to the proof."""
from fractions import Fraction
from math import factorial

def cutoff(m, n):
    # h-bounded words by length and alphabet size.
    C = [[factorial(i)//(factorial(k)*factorial(i-k)) for k in range(i+1)]
         for i in range(n+1)]
    S = m**n
    total = 0
    for h in range(n):
        words = [1] + [0]*n
        for _ in range(m):
            words = [sum(words[i-k]*C[i][k] for k in range(min(i,h)+1))
                     for i in range(n+1)]
        total += S - words[n]
    return Fraction((m-1)*S, m*total+(m-1-n)*S)

def decimal(x):
    hundredths = round(x*10000)
    return "%d.%02d" % divmod(hundredths, 100)

if __name__ == "__main__":
    print("Thresholds in percent. Columns give sample sizes.")
    print("m    3     4     5     10    20    30    50")
    for m in (2, 3, 5, 10, 50):
        print(m, *(decimal(cutoff(m,n)) for n in (3,4,5,10,20,30,50)))
    a, b = cutoff(3, 28), cutoff(3, 29)
    assert a > Fraction(1,5) > b
    print("Three names, 28 votes", a, decimal(a))
    print("Three names, 29 votes", b, decimal(b))

