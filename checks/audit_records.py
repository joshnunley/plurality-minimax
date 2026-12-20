"""Verify index ranges and threshold units in the replayed field records.

The proof that the grids enclose the true expectations remains mathematical.
See RecurrenceBounds and AnalyticalBounds in lean/VoteBridgeRanges.lean.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import comb

here = Path(__file__).resolve().parent


def require(ok, *context):
    if not ok:
        raise ValueError(" ".join(map(str,context)))


def end(m):
    # VoteBridgeRanges.fieldEnd
    if m <= 9: return 10**6
    if m == 10: return 16000
    if m <= 14: return 9000
    if m <= 32: return 5000
    if m <= 63: return 49*m
    if m <= 127: return 25*m
    if m <= 511: return 16*m
    return 0


def field_records(field, tie):
    slopes = iter(field.splitlines())
    margins = iter(tie.splitlines())
    for m in range(3,33):
        j, top, gap = map(int,next(slopes).split())
        require((j,top)==(m,end(m)) and gap>4, "PairChecks anchor",m)
    for first,last,N,H in [(33,127,3200,128),(128,511,8192,72)]:
        raw = next(slopes)
        require(raw==next(margins), "cap records differ", first)
        i,j,stop,height,tests,gap = map(int,raw.split())
        expected = sum(end(m)-max(101,m)+1 for m in range(first,last+1))
        require((i,j,stop,height,tests)==(first,last,N,H,expected),"cap coverage",first)
        require(gap*100000 > 2**55,"PairChecks cap", first)
    # The first of these is extra. Lean already proves the bound for m>=2n.
    for label,lim in [(".25 to .5",1850),(".5 to 1",1850),("33 63",1700),
                      ("64 127",1700),("128 255",1700),("256 511",1700)]:
        prefix,value = next(margins).rsplit(" ",1)
        require(prefix=="alpha "+label and 0<int(value)<=lim,"CapCheck",label)
    for m, pair in zip(range(3,33),field.splitlines()[:30],strict=True):
        require(next(margins)==pair,"anchor records differ",m)
        tag,j,top,a = next(margins).split()
        require((tag,int(j),int(top))==("alpha",m,min(90000,end(m))),"anchor range",m)
        require(0<int(a)<=(1500 if m<=9 else 1700),"AnchorCheck",m)
    for m in range(3,33):
        tag,j,low,witness,large,margin = next(margins).split()
        require(tag=="tail" and int(j)==m and 101<=int(witness)<1024 and
                min(int(low),int(large),int(margin))>=0,"written tail test",m)
    for m in range(3,10):
        label,a = next(margins).rsplit(" ",1)
        require(label==f"normal alpha {m}" and 0<int(a)<=15000,"normal margin",m)
    for lo,hi in [(10,10),(11,11),(12,14),(15,17),(18,20),(21,31),(32,63),
                  (64,127),(128,0),(512,0)]:
        label,a = next(margins).rsplit(" ",1)
        require(label==f"dense alpha {lo} {hi}" and 0<int(a)<=17000,"dense margin",lo)
    for lo,hi,limit in [(64,256,18500),(256,2304,17000)]:
        label,a = next(margins).rsplit(" ",1)
        require(label==f"small ratio alpha {lo} {hi}" and 0<int(a)<=limit,"ratio",lo)
    require(next(margins,None) is None, "extra margin record")
    print("RecurrenceBounds: pair gaps, alpha limits, grid units and field endpoints match")
    print("AnalyticalBounds: written estimates still required, including sparse fields")


def exact_records(rows, tails):
    total = 0
    for n,line in zip(range(5,101),rows.splitlines(),strict=True):
        size,count = map(int,line.split())
        require(size==n and count==(2*n+2)*(n+1)**2,"GridIdentity",n)
        total += count
    cases = 0
    for m,line in zip(range(3,33),tails.splitlines(),strict=True):
        j,a,peak,near,far = line.split()
        require(int(j)==m and Q(a)==(Q(3,2) if m<=9 else Q(17,10)), "alphaSmall",m)
        require(int(peak)==max(comb(100,i)*(m-1)**(100-i) for i in range(101)),
                "EndpointChecks", m)
        expected = sum((n-1)//2-n//m for n in range(101,1024))
        require(int(near)+int(far)==expected, "ShortChecks coverage",m)
        cases += expected
    print(f"IntegerChecks: {total:,} prefix entries, {cases:,} tail thresholds")
    print("These totals check coverage. They are not proofs of the inequalities.")


def main():
    def data(name):
        return (here / (name+".txt")).read_text()
    field_records(data("field"),data("tie"))
    exact_records(data("packed_interface"),data("tail_interface"))


if __name__=="__main__":
    print("Reading reference records only. Use verify.py for a fresh replay.")
    main()
