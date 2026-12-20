# Reproduction notes

The Lean transcript contains the output of all 413 modules in manifest order, with 783 requested axiom reports. The reference replay used Lean 4.33.1 on x86-64 Linux, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Warnings were treated as errors. The proof files and build manifest were checked against the release hashes.

The replay started with a fresh build directory and compiled the first 322 modules. A shared filesystem stall interrupted the next module. The replay resumed with a node-local copy of the same Lean executable and shared libraries and the 322 freshly built dependency files. The transcript joins the completed prefix and the successful continuation starting with VoteRunnerPeak. No output of a failed attempt is counted as a proof. The public command runs the manifest from the beginning.

The calculation transcript includes the arithmetic source and record checksums, the five-vote example and the full run on twelve workers. The coefficient and tail comparisons run in addition to the original paper programs. Job transcripts contain results for the reference environment. Fresh runs can differ in compiler banners, elapsed time and line wrapping.

To check that an audit can detect mistakes, run `python3 -B test_verification.py` at the repository root. The tests use in-memory changes. They substitute a wrong but positive coefficient, drop a sample size, alter a threshold count, change a margin parameter, reduce a gap, drop an axiom report and add a spurious axiom. A passing test means the indicated change was rejected. This is a test of the audit code, independent of the mathematical proof.
