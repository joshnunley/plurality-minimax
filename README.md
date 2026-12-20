# The exact minimax cutoff for Plurality with unobserved voters

Joshua Nunley · Verification package for preprint v1 · [Version 1.0.0](https://github.com/joshnunley/plurality-minimax/tree/v1.0.0)

When does uncertainty about a missing electorate justify departing from the largest sample count? If $M$ is the maximum count in $n$ independent uniform draws on $m$ names, the missing fraction at the cutoff is

$$
\varepsilon_* = \frac{m-1}{m\,\mathbb E M-n+m-1}.
$$

Plurality with uniform ties is minimax through equality. At and above the cutoff a ballot replacement rule attains the benchmark for known covered shares. At equality every optimal rule chooses a sample winner. Above the cutoff every optimal rule sometimes chooses a strict loser.

## How to check the proof

Start at [the two main statements](lean/VotePaper.lean) and [the verification guide](VERIFY.md). The guide connects the hypotheses to the exact code, including the grid indices, the normalization of the slopes, the sign of the comparisons, and the written error estimates.

```sh
python3 verify.py example
python3 verify.py records
python3 verify.py all --workers 12
```

The first command is a small example using the Python standard library. The second reads the reference evidence. The third rebuilds the Lean sources, reruns the calculations and checks the records. The default is one worker. See [dependencies and separate commands](VERIFY.md#run-the-audit).

## What has been proved in Lean

For any sample size and field, [VoteBelow](lean/VoteBelow.lean) handles minimaxity through the cutoff and the strict gap and unique leading witness below it. [VoteBridgeDecision](lean/VoteBridgeDecision.lean) gives the response of every benchmark rule, the tie conclusion, and direct decision statements. [VotePaper](lean/VotePaper.lean) derives Theorems 1 and 2 **conditional on three explicitly named inputs**.

* `IntegerChecks` comes from exact finite calculations. Lean proves the extensions from the finite grids and inequalities.
* `RecurrenceBounds` uses finite grid calculations together with the written proofs of correctness and error bounds for the recurrences.
* `AnalyticalBounds` requires the remaining mathematical estimates in the paper, including the use of numerical constants on infinite ranges.

This is a computer-assisted proof with partial Lean verification. The external programs are separate from the Lean kernel. A successful build verifies the formal implications. The [guide](VERIFY.md) identifies what still needs human reading.

## Contents and provenance

* [Lean sources](lean/modules.txt) and [calculation programs](checks/verify.py)
* [Lean transcript](evidence/lean.log) and [calculation transcript](evidence/checks.log)
* [Checksums](SHA256SUMS) and [reproduction notes](evidence/README.md)

Joshua Nunley directed the work. OpenAI Codex (GPT-6) contributed extensively to the mathematics, implementation, formal proofs and writing. A separate AI review checked the presentation and the correspondence between the mathematical statements and the code. Some parts of the argument have been checked and understood by a human. The manuscript is distributed separately.
