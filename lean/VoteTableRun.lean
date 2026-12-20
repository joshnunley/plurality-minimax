import VoteTableEntry

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

def units (w : A → ℝ) (b a j : A) :=
  (((rest b a).erase j).toList.filter (fun i => decide (w i = 1))).length

def run (n : ℕ) (r z : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ k ∈ range (n+1), ∑ h ∈ range (n+1), coef n k h r z * f k h

/-- Change in the runner-up's win probability, in unnormalized weights. -/
def v (n : ℕ) (r z x : ℝ) := run n r z (fun k h => x^h * (x*k - h))

/-- The leader's advantage in win probability, in unnormalized weights. -/
def diff (n : ℕ) (r z x : ℝ) := run n r z (fun k h => x^k - x^h)

theorem run_eq {w : A → ℝ} {j : A} (hne : a ≠ b) (hj : j ∈ rest b a)
    (hw : ∀ i ∈ (rest b a).erase j, w i = 1 ∨ w i = 0) (hn : 0 < n)
    (f : ℕ → ℕ → ℝ) :
    value w b a n f = run n (units w b a j) (w j)
      (fun k h => w b^k * w a^h * f k h) := by
  rw [by_entries w hne,run]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  rw [entry_eq hj hw hn,units]
  ring

theorem v_eq {w : A → ℝ} {j : A} (hne : a ≠ b) (hj : j ∈ rest b a)
    (hw : ∀ i ∈ (rest b a).erase j, w i = 1 ∨ w i = 0)
    (hb : w b = 1) (hn : 0 < n) :
    v n (units w b a j) (w j) (w a) =
      value w b a n (fun k h => w a * k - w b * h) := by
  rw [run_eq hne hj hw hn]
  simp only [hb,one_pow,one_mul,v]

theorem diff_eq {w : A → ℝ} {j : A} (hne : a ≠ b) (hj : j ∈ rest b a)
    (hw : ∀ i ∈ (rest b a).erase j, w i = 1 ∨ w i = 0)
    (hb : w b = 1) (hn : 0 < n) :
    diff n (units w b a j) (w j) (w a) =
      value w a b n (fun _ _ => 1) - value w b a n (fun _ _ => 1) := by
  rw [run_eq hne hj hw hn,run_eq (j:=j) hne.symm (by rwa [rest_comm]) (by rwa [rest_comm]) hn]
  simp only [hb,one_pow,one_mul,mul_one,diff,run,units,rest_comm a b,mul_sub,sum_sub_distrib]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.v_eq
#print axioms Votes.Phase.Table.diff_eq

