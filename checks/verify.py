"""Reproduce the cutoff proof calculations and compare the saved records.

Run on a compute node with Python 3.12, Boost and g++ 14 or compatible.
The default uses one worker. Pass --workers N to use N concurrent tasks.
No cached scientific calculations are used. The two C++ jobs check both
the uniform slope bounds and the bounds for the winning margin.
"""
from concurrent.futures import ThreadPoolExecutor
import argparse
import difflib
from pathlib import Path
import subprocess
import sys
import tempfile
import audit_records

here = Path(__file__).resolve().parent


def command(cwd, *args):
    return subprocess.run(args, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE).stdout


def run(key, temp):
    if isinstance(key, tuple):
        return command(here, sys.executable, '-B', 'packed_interface.py', str(key[1]))
    if isinstance(key, int):
        return command(here, sys.executable, "-B", "packed.py", str(key), str(key))
    if key in ("field_caps", "field_anchor"):
        binary = str(Path(temp) / key)
        command(here, "g++", "-std=c++20", "-O3", "-DMARGIN", key+".cpp", "-o", binary)
        return command(here, binary)
    return command(here, sys.executable, "-B", key+".py")


def compare(path, content):
    before = path.read_text().splitlines()
    after = content.splitlines()
    if before != after:
        print("\n".join(difflib.unified_diff(before, after)), flush=True)
        raise RuntimeError(f"Output differs for {path.name}")
    print("Matched", path.name, f"({len(before)} lines)", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--example", action="store_true",
                        help="Walk through n=5 with the Python standard library alone.")
    args = parser.parse_args()
    if not __debug__ or not 1 <= args.workers:
        raise ValueError("Enable assertions and supply a positive worker count.")
    if args.example:
        import packed
        import packed_interface
        from leaders import differences
        n, i, h = 5, 1, 1
        print("Example only. n=5, i=1, h=1. Appended branch, k=r+2.")
        packed_interface.compare(n)
        index = (n+1)*(h+1)+i
        row = [list(packed.table(n,r+2))[index] for r in range(2*n+2)]
        print("partialRow at r=0..11:", row)
        print("FirstEntries through order 10, plus vanishing order 11:", differences(row))
        packed.check(n)
        print("Example passed. Full replay requires verify.py without --example.")
        return
    print(sys.version.splitlines()[0], flush=True)
    print(command(here, "g++", "--version").splitlines()[0], flush=True)
    basic = ("incumbents", "incumbents_audit", "convex_audit", "thresholds")
    jobs = ("field_caps", "field_anchor", "field_bounds", "tie_bounds") + basic
    with tempfile.TemporaryDirectory() as temp, ThreadPoolExecutor(args.workers) as pool:
        f = {key: pool.submit(run, key, temp) for key in jobs}
        tails = pool.submit(run, "tail_interface", temp)
        grid = {n: pool.submit(run, ("grid",n), temp) for n in range(100,4,-1)}
        rows = {n: pool.submit(run, n, temp) for n in range(100,4,-1)}
        for key in basic:
            compare(here / (key+".txt"), f[key].result())
        anchor = f["field_anchor"].result()
        caps = f["field_caps"].result()
        slopes = "".join(s for s in (anchor+caps).splitlines(True) if not s.startswith("alpha "))
        compare(here / "field.txt", slopes + f["field_bounds"].result())
        compare(here / "tie.txt", caps + anchor + f["tie_bounds"].result())
        compare(here / "packed.txt", "".join(rows[n].result() for n in range(5,101)))
        compare(here / "packed_interface.txt", "".join(grid[n].result() for n in range(5,101)))
        compare(here / "tail_interface.txt", tails.result())
    audit_records.main()
    print("All computational checks passed. See VERIFY.md for the remaining written inputs.", flush=True)


if __name__ == "__main__":
    main()

