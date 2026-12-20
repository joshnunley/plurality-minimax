import VoteMinor

open Finset Function
noncomputable section
namespace Votes.Caps

def allowance (k h g l a b : ℝ) :=
  (a - 2*h*l*k^2 - b*(k+1)) * (k+1)^2 * (k+2) +
    k^2*(k-g)*(k-g-1) * (2*(h+1)*l*(k+1)+(g+3)*(3*h+2)*(k+2))

def flatBudget (g l : ℝ) := allowance l 0 g l (3*l*l*g) (l^2)
def stepBudget (h g l : ℝ) := allowance (l+h) h g l
  (3*(h+1)*l*((l+h)^2-(l+h-g)^2)) (2*(l+h)*(l+h-g))

theorem flat_one {w : ℝ} (hw : 0 ≤ w) : 0 ≤ flatBudget 1 (2+w) := by
  unfold flatBudget allowance
  ring_nf
  positivity

theorem flat_two {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ flatBudget (2+v) (2+v+w) := by
  unfold flatBudget allowance
  ring_nf
  positivity

theorem step_one {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ stepBudget (1+u) (1+v) (2+v+w) := by
  unfold stepBudget allowance
  ring_nf
  positivity

theorem step_two {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ stepBudget (2+u) (1+v) (1+v+w) := by
  unfold stepBudget allowance
  ring_nf
  positivity

theorem step_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ stepBudget (1+u) (2+v) (2+v+w) := by
  unfold stepBudget allowance
  ring_nf
  positivity

end Votes.Caps
#print axioms Votes.Caps.step_one
#print axioms Votes.Caps.step_two
#print axioms Votes.Caps.step_three

