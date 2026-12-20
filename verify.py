#!/usr/bin/env python3
"""Replay the release and audit the stated scope. Requires Python 3.12."""
import argparse
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def inventory():
    for record in (ROOT/"SHA256SUMS").read_text().splitlines():
        digest,name = record.split("  ",1)
        require(sha256((ROOT/name).read_bytes()).hexdigest()==digest, f"Changed file: {name}")
    print("Release file hashes match.",flush=True)


def audit_lean(log):
    modules = (LEAN/"modules.txt").read_text().splitlines()
    require(Counter(modules)==Counter(p.name for p in LEAN.glob("*.lean")),
            "The Lean source inventory differs from modules.txt")
    require(re.findall(r"^Checking (\S+)$",log,re.M)==modules,
            "Unexpected, repeated or missing module in Lean replay")
    requested = []
    for path in modules:
        source = (LEAN/path).read_text()
        requested.extend(re.findall(r"^#print axioms (\S+)$", source, re.M))
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b",source),
                f"Review placeholder or extra trust in {path}")
    expected = {"propext","Classical.choice","Quot.sound"}
    names = []
    for line in log.splitlines():
        if line.startswith("Checking ") or not line.strip():
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line)
        if m:
            require(set(m.group(2).split(", ")) <= expected, "Unexpected axiom: "+line)
            names.append(m.group(1))
        else:
            m = re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
            require(m, "Unexpected Lean output: "+line)
            names.append(m.group(1))
    require(Counter(names)==Counter(requested), "Axiom reports do not match the source requests")
    for key in ("core_of_grid","small_field_tests","all_fields","decision_from_checks","paper"):
        require("Votes.Phase.Sparse."+key in names, "Missing result: "+key)
    print(f"Lean: {len(modules)} modules, {len(names)} axiom reports, standard axioms only.")
    print("paper is an implication. IntegerChecks, RecurrenceBounds and AnalyticalBounds remain inputs.")


def build():
    env = os.environ.copy()
    env.pop("LEAN_BUILD_DIR",None)
    if not env.get("MATHLIB_PACKAGES"):
        subprocess.run(["lake","update"],cwd=LEAN,check=True,env=env)
        subprocess.run(["lake","exe","cache","get"],cwd=LEAN,check=True,env=env)
    pkg = Path(env.get("MATHLIB_PACKAGES",LEAN/".lake/packages")).resolve()
    env["MATHLIB_PACKAGES"] = str(pkg)
    commit = subprocess.check_output(["git","-C",str(pkg/"mathlib"),"rev-parse","HEAD"],text=True).strip()
    require(commit=="0df444a360eaa60ab8c11dca51a86af692955474","Unexpected Mathlib commit")
    with tempfile.TemporaryDirectory() as d:
        env["LEAN_BUILD_DIR"]=d
        process=subprocess.Popen(["sh","check.sh"],cwd=LEAN,env=env,stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT,text=True)
        lines=[]
        for line in process.stdout:
            print(line,end="",flush=True)
            lines.append(line)
        require(process.wait()==0,"Lean stopped before completing the manifest")
        audit_lean("".join(lines))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["all","records","example","lean","checks"],nargs="?",default="all")
    parser.add_argument("--workers",type=int,default=1)
    opt=parser.parse_args()
    inventory()
    if opt.mode=="records":
        audit_lean((ROOT/"evidence/lean.log").read_text())
        subprocess.run([sys.executable,"-B","checks/audit_records.py"],cwd=ROOT,check=True)
        return
    if opt.mode=="example":
        subprocess.run([sys.executable,"-B","checks/verify.py","--example"],cwd=ROOT,check=True)
        return
    if opt.mode in ("all","lean"):
        build()
    if opt.mode in ("all","checks"):
        subprocess.run([sys.executable,"-B","checks/verify.py","--workers",str(opt.workers)],
                       cwd=ROOT,check=True)
    print("Read VERIFY.md for the mathematical inputs and error estimates outside this replay.")


if __name__=="__main__":
    main()
