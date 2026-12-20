"""Exercise the audit's failure paths on small, in-memory modifications."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
import verify
sys.path.insert(0,str(ROOT/"checks"))
import audit_records as records
import packed_interface as grid


def record(name):
    return (ROOT/"checks"/(name+".txt")).read_text()


class Corruption(unittest.TestCase):
    def test_wrong_coefficient(self):
        # A positive perturbation to an already positive coefficient. Its sign
        # alone cannot reveal that it is now the wrong coefficient.
        original = grid.packed.table
        def modified(n,k):
            for index,v in enumerate(original(n,k)):
                yield v + int(index==13 and k==2)
        with patch.object(grid.packed,"table",modified):
            with self.assertRaisesRegex(ValueError, "partialRow"):
                grid.compare(5)

    def test_missing_sample_size(self):
        rows=record("packed_interface").splitlines()
        with self.assertRaises(ValueError):
            records.exact_records("\n".join(rows[:-1]),record("tail_interface"))

    def test_wrong_alpha(self):
        with self.assertRaisesRegex(ValueError,"alphaSmall"):
            records.exact_records(record("packed_interface"),
                                  record("tail_interface").replace("3/2","17/10",1))

    def test_missing_threshold(self):
        tails=record("tail_interface").splitlines()
        row=tails[0].split()
        row[-1]=str(int(row[-1])-1)
        tails[0]=" ".join(row)
        with self.assertRaisesRegex(ValueError,"coverage"):
            records.exact_records(record("packed_interface"),"\n".join(tails))

    def test_insufficient_gap(self):
        rows=record("field").splitlines()
        rows[0]="3 1000000 3"
        with self.assertRaisesRegex(ValueError,"PairChecks"):
            records.field_records("\n".join(rows),record("tie"))

    def test_incomplete_lean_log(self):
        log=(ROOT/"evidence/lean.log").read_text()
        with self.assertRaisesRegex(RuntimeError,"Axiom reports"):
            verify.audit_lean("\n".join(log.splitlines()[:-1]))

    def test_unexpected_axiom(self):
        log=(ROOT/"evidence/lean.log").read_text()
        with self.assertRaisesRegex(RuntimeError,"Unexpected axiom"):
            verify.audit_lean(log.replace("propext","untrusted",1))


if __name__=="__main__":
    unittest.main(verbosity=2)
