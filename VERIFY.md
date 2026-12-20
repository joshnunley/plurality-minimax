# How the calculations enter the proof

Start with [VotePaper.lean](lean/VotePaper.lean). The declaration `Votes.Phase.Sparse.paper` proves the two main statements from exactly three named inputs. Open each input in the table to inspect its quantifiers. A Lean build verifies the implication. No Python or C++ output is imported as a Lean axiom. Reading a transcript alone establishes neither a calculation nor the correctness of a program.

| Hypothesis of `paper` | What to reproduce | What the reader still needs to check |
| --- | --- | --- |
| [IntegerChecks](lean/VotePaper.lean) | [PackedChecks](lean/VoteBridgeGrid.lean) for 5–100 votes and [SmallChecks](lean/VoteBridgeSmall.lean) for 3–32 names | Check the integer programs against the formulas below. Lean handles the extensions to infinitely many field sizes, thresholds, and real weights. |
| [RecurrenceBounds](lean/VoteBridgeRanges.lean) | Two C++ programs with `-DMARGIN`. Compare [field.txt](checks/field.txt) and [tie.txt](checks/tie.txt). | Check the recurrences and the enclosures in §§14, 15 and 17. Lean checks that the specified error bounds, signs and normalizations suffice. |
| [AnalyticalBounds](lean/VoteBridgeRanges.lean) | [field_bounds.py](checks/field_bounds.py) and [tie_bounds.py](checks/tie_bounds.py) check constants in the written estimates. | The estimates themselves still need the paper. This includes the infinite field and sample ranges, the sparse comparison and the normal and entropy estimates. Finite tests of constants do not establish these claims by themselves. |

## Run the audit

From the repository root, with Python 3.12, run the small example first.

```sh
python3 verify.py example
python3 verify.py records
python3 verify.py all --workers 12
```

The example uses only the Python standard library. The records command checks file hashes, the recorded axiom reports, dimensions and inequality thresholds. It does no fresh proof build or exhaustive search. The full command rebuilds Lean in a fresh directory and reruns every calculation. Use `lean` or `checks` instead of `all` to run them separately. More workers increase memory use. A serial run is the default. A mismatch stops the command.

For a complete replay install Git, elan, Python 3.12, a C++20 compiler named `g++` with 128-bit integer support, and Boost.Multiprecision headers. The reference build uses Lean 4.33.1, [Mathlib at the pinned revision](lean/lakefile.toml), Python 3.12.11, GCC 14.2.0 and Boost 1.86.0. Leave Python and C++ assertions enabled. The first run uses Lake to fetch dependencies and the Mathlib cache. An existing built package directory can instead be supplied with `MATHLIB_PACKAGES` as an absolute path. The full replay checks the Mathlib commit. [The Lean manifest](lean/modules.txt) lists files in build order.

## 1. Follow one coefficient from Python to Lean

For the five-ballot example take $i=1$ and $h=1$. For each $r$ starting at zero the relevant number is the coefficient of $x-1$ summed over the constant and linear powers of $z$. The first three values are 972000, 10915200 and 65502000. Subtraction gives first difference 9943200 and second difference 44643600. The example prints all twelve values and the leading differences. Orders 0 through 10 supply [FirstEntries](lean/VoteBridgePacked.lean). Order 11 checks the predicted vanishing. The example also compares all 432 prefix entries in this size, then runs the original sign test.

### A. Match the indices and the scale

In §11 write $L=\operatorname{lcm}(1,\ldots,n)$, $r=k-2$, $S=x+1+r+z$. There are $r$ extra unit names in addition to the leader, the runner-up and the residual name. The appended field has $r+3$ names. The code's $Q,M,F$ include the factor $L$. Its $M$ is a moment polynomial here.

| Mathematical object | Lean | Program |
| --- | --- | --- |
| Cleared right side minus left side | [slack](lean/VoteBridgePacked.lean), [Table.test](lean/VoteTableTest.lean) at equal indices $r,r$ | Appended branch of [packed.table](checks/packed.py) computes $L\,\mathrm{slack}/x$ |
| Winner derivative | [Table.v](lean/VoteTableRun.lean) | $D=M-Q_x=L\,v/x$ |
| Loss | $S^n-\mathrm{Table.diff}$ | $kQ+F=L(S^n-\mathrm{diff})$ |
| Cleared price | [Table.base](lean/VoteTableBase.lean) $=v(n,r,1,1)$ | [slope(k+1,n)](checks/leaders.py) $=(r+3)^{n-1} c_{r+3}$ |
| Prefix through degree $h$ in $z$ at power $i$ in $x-1$ | [partialRow](lean/VoteBridgePacked.lean) | Zero-based index $(n+1)(h+1)+i$ in `table(n,r+2)`. Its first $n+1$ rows are a separate unappended test. |

[GridIdentity](lean/VoteBridgeGrid.lean) multiplies back by $x$. Thus the identity has no singularity at $x=0$. The certificate array consists of the coefficients before prefix summation. Consecutive prefix differences recover it exactly. Values outside the finite grid can be assigned arbitrarily.

### B. Check the translation independently

[packed_interface.py](checks/packed_interface.py) imports `packed` only to read its output. Its second calculation uses [Table.U](lean/VoteTableMoment.lean) directly. With $W(k,t,e,r)=L\,t!\,U(k,t,e,r)$, its recurrence for $t>0$ is

$$
 W(k,t,e,r)=r\sum_{a=0}^{\min(k,t)-1}\binom{t-1}{a}
 W(k,t-1-a,e+\mathbf 1_{a+1=k},r-1).
$$

At zero remaining votes the answer is $L/(e+1)$. When $k>t$ no new tie is possible and the value is $r^tL/(e+1)$. If $t>kr$ the capacity is insufficient. Here $k$ inside $W$ is a count height, distinct from the paper's field parameter. Inspect [outer and coef](lean/VoteTableOuter.lean) alongside `direct`. The three binomial factors allocate runner-up, leader and residual counts. A term of weight $C$ with runner-up count $k$ and leader count $h$ adds $C x^h(xk-h)$ to $Lv$ and $C(x^k-x^h)$ to $L\,\mathrm{diff}$. The code shifts the first polynomial down by one power. Its constant term before the shift is zero. It forms the loss from the multinomial expansion and evaluates the price at $(1,1)$.

The direct check uses Horner substitution for $x=1+y$ independently of the occupancy program's binomial transform. It compares every prefix for $0\le i,h\le n$ and $0\le r\le 2n+1$. This is stronger than comparing evaluations on the grid required by Lean. [packed_interface.txt](checks/packed_interface.txt) lists $n$ and $(2n+2)(n+1)^2$ comparisons. Across 96 sizes there are 53,065,152 exact comparisons. [packed.txt](checks/packed.txt) instead counts nonzero differences in the original program, including its separate unappended tests.

### C. See where the finite calculation ends

[Deg.normalized](lean/VoteBridgePolynomial.lean) proves the degree bound in $r$ from the recurrence. [Deg.slack_var](lean/VoteBridgeVariables.lean) bounds each weight degree by $n+1$. [Deg.grid_eq](lean/VoteBridgeInterpolation.lean) and [grid_real](lean/VoteBridgeGrid.lean) extend the grid identity to real $x,z$. The sign calculation checks orders $0,\ldots,2n$ at $r=0$ by successive differences. [signed_grid and core_of_grid](lean/VoteBridgeGrid.lean) use linearity, prefix summation, and [recenter](lean/VoteBridgePacked.lean) to conclude [Table.Core](lean/VoteTableCore.lean) for every $r\ge0$, $x\ge1$, $0\le z\le1$.

For $n\le 4$ or two names, Lean has [initial](lean/VotePhase.lean). For $5\le n\le100$ use `Table.cutoff_from_core`. For $n\ge101$ the forced-ballot reduction needs ordinary sizes $l$ with $n=l+t$ and $t^2<l$. This implies $l\ge91$. At $91\le l\le100$, [weak_of_core](lean/VoteBridgeTie.lean) takes $x=1$, using equality of the tied win probabilities. Thus the proof never silently asks the large-sample calculation for a smaller input. It also checks every required subfield after removing a name.
## 2. Trace the binomial tests in §14

In this section $n$ denotes the ordinary sample size. Write $m$ for the subfield size, $k=m-1$, $h=l-1$ for the threshold used in Lean, $p=\Pr(\mathrm{Bin}(n,1/m)>h)$ and $f=\Pr(\mathrm{Bin}(n-1,1/m)=h)$. The threshold condition is **strict** on both sides, $n<mh$ and $2h<n$. For $3\le m\le32$, $a=3/2$ through nine names and $17/10$ thereafter. This is a sufficient upper bound on the paper's $\alpha$.

[tail_interface.py](checks/tail_interface.py) directly evaluates the three fields of [SmallChecks](lean/VoteBridgeSmall.lean). This companion calculation uses the same sufficient inequalities as the paper, with a shorter bound for the infinite tail. [tie_bounds.py](checks/tie_bounds.py) independently reproduces the paper's 18-term route.

| Lean input | Finite calculation | Why it suffices |
| --- | --- | --- |
| [ShortChecks](lean/VoteBridgeTail.lean) | For every $101\le n<1024$ and eligible $h$, check $2(1+a)f\le kp$ or check every $s>h$ for the far-atom bound. | [short_tail](lean/VoteBridgeTail.lean) clears the denominators using `atom_as_integer` and `mass_above`. It uses the first alternative only for $mp\le1$. |
| [EndpointChecks](lean/VoteBridgeTail.lean) | For each $m$, maximize $\binom{100}{h}k^{100-h}$ over all 101 heights. Multiply by $a/m^{100}$ to obtain $y$. Test $t^m\le0.9(1-1/m)(t-y)$ at $1/2$ and $1-1/m$. | `atom_bound_from_100` propagates the bound by the binomial recurrence. [middle_tail](lean/VoteBridgeMiddle.lean) proves the interval bound and uses the median and mean estimates for $mp\ge1$. |
| [FiveChecks](lean/VoteBridgeFive.lean) | With $b=1/m+0.064$ and $q=(1-b)/(kb)$, check $k\sum_{i=0}^4 q^i\ge2(1+a)mb$ for all 30 field sizes. | For $n\ge1024$ and $(h+1)/n\le1/m+0.06$, the next four steps cost at most $4/1024$. `five_ratio` bounds five successive masses. Beyond that threshold [distant_atom](lean/VoteBridgeFar.lean) proves the exponential bound in Lean. |

For a hand check of `finite`, $B_h=\binom nh k^{n-h}$, the running tail before adding $B_h$ equals $m^np$, and $B_h(n-h)/(nk)=m^{n-1} f$. The descending loop maintains the conjunction of far tests through $n$. For $2s>n$ the atom vanishes. If a far test fails the loop checks the ratio directly at every remaining threshold. [tail_interface.txt](checks/tail_interface.txt) gives the field size, $a$, the maximum numerator and the counts of ratio and far tests. The total is 6,445,645 thresholds.

## 3. Audit the recurrence enclosures in §§14–17

[VoteBridgeField](lean/VoteBridgeField.lean) distinguishes the Lean quantity `slope` $=\mathbb E M-n/m$ from `fieldSlope` $=c_m=\mathrm{slope}/(1-1/m)$. In particular, a decreasing $c_m$ means an **increasing** cutoff. `PairChecks` places the previous field first. For two stored values $P,Q$ on a scale $S$, the specified error is in grid units. The conditions are $|S c_{m-1}-P|\le e$, $|S c_m-Q|\le e$ and $P-Q\ge\delta$. Lean checks $2e\le\delta$ before using the ordering.

| Program | Comparisons | Error and separation | Margin input |
| --- | --- | --- | --- |
| [field_anchor.cpp](checks/field_anchor.cpp) | 3–9 names through 1,000,000 ballots, 10 through 16,000, 11–14 through 9,000, 15–32 through 5,000 | $S=2^{40}$, $e=2$, $\delta=4$. Internal precision is 384 or 1728 fractional bits. | [margin.hpp](checks/margin.hpp), 101 through the smaller of the corresponding endpoint and 90,000 |
| [field_caps.cpp](checks/field_caps.cpp) | From $\max(101,m)$ through $49m$ at 33–63 names, $25m$ at 64–127, $16m$ at 128–511 | $S=2^{55}$, $e=4S/10^6$, $\delta=S/10^5$. The two height cutoffs are 128 and 72. | [margin_cap.hpp](checks/margin_cap.hpp), from $\max(101,\lceil m/4\rceil)$ through the same endpoints |

[AnchorCheck and CapCheck](lean/VoteBridgeMargin.lean) make the needed rounding directions explicit. With $g$ the mean winning margin, the target is $(m-2)c_m\le a m(c_m-g)$. Use $a=1.5$ for at most nine names, $1.7$ for the other dense cases and $1.85$ for $n<m<2n$.

* In the anchor calculation $v$ stores $S c_m$ to within two units and $w$ bounds $S\mathbb E c_{m-1}(n-X)$ from below for the deleted name's count $X$. The floor in the subtraction makes the stored $G$ an upper bound for $Sg$. See [gap_scale_exact](lean/VoteBridgeField.lean) for the deletion identity. Compare with the two assertions immediately after `bound` in [margin.hpp](checks/margin.hpp). The proof that the integer-weight calculation gives a lower bound for $w$'s target is in §14.
* In the cap calculation the code rounds $c_m$ down to millionths, subtracts five units, and rounds its product with $(m-1)/m$ down again. Divide these two integers by a million to obtain the witnesses $c,v$ of `CapCheck`. The last assertion before the bound on the printed value checks the cross product with the target $a$. Lean derives the margin using [margin_simple](lean/VoteFieldMargin.lean).
* [audit_records.py](checks/audit_records.py) checks the minimum pair gaps, the printed upper bounds, counts and endpoints. The C++ checks run on every applicable entry before the records are summarized. The records do not contain each underlying probability. The paper justifies the stability of the uniform recurrence, the cap truncation, the grid error bounds and the weighted deletion estimate.

## 4. Identify the remaining written implications

Inspect the case split in [all_fields](lean/VoteBridgeRanges.lean). For $m\ge33$ the [wide-field reduction](lean/VoteTailWideFinish.lean) supplies the tail argument. [margin_twice](lean/VotePairMargin.lean) supplies the margin for $2n\le m\le4n$. [adjacent_sparse and sparse_field_tests](lean/VoteDiluteFinish.lean) give the comparison at $m\ge4n$ and the complete test at $m>4n$. The remaining analytical hypotheses are exactly these.

| Field of AnalyticalBounds | Range still requiring the paper | Where to look |
| --- | --- | --- |
| `dense` | $3\le m\le n$, $n>\mathrm{fieldEnd}(m)$ | §15, including the normal comparison from §18 for small fields and the large-field estimates |
| `sparse` | $n<m<4n$ | §16, including the height and tie estimates |
| `margin` | $3\le m<2n$, $n>\mathrm{marginEnd}(m)$ | §14, with its estimates from §§15 and 18 |

All three use $n\ge101$. The two endpoint functions are [defined in Lean](lean/VoteBridgeRanges.lean). They are zero from 512 names onward. The constants in the analytical estimates have separate rational checks. The general theorems about the recurrence and the entropy estimates in the paper are outside the formal claim. The displayed field hypotheses have no restriction to the original number of names. The argument must cover each smaller field used after deletion.

## 5. Read the decision claims without the external inputs

[through_cutoff and below](lean/VoteBelow.lean) give minimaxity through equality, the strict gap below and the unique leading comparison below for arbitrary sample and field sizes. [strict_value](lean/VoteBridgeDecision.lean) states the strict value conclusion directly. These need no computational input. Proposition 3 and the conditional selection consequences use [response_and_count and uniform_ties](lean/VoteBridgeDecision.lean), [mean_deficit and probability_lower](lean/VoteSelectionShortfall.lean) and [rigidity](lean/VoteNecessary.lean). Applying them to every optimal rule above the cutoff uses the full decision result. The replacement rule occurs in [TwoRegimes.above](lean/VoteCertificate.lean).

For the paper's pivot calculation [incumbents.py](checks/incumbents.py), the Lean proof independently supplies [pivots](lean/VoteBelow.lean). The direct enumeration in [incumbents_audit.py](checks/incumbents_audit.py), the transfer test [convex_audit.py](checks/convex_audit.py), and the numerical table [thresholds.py](checks/thresholds.py) are audits or illustrations. They are not premises of `paper`.

