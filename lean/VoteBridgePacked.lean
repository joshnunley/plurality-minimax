import VoteTableCore
import VotePrefixWeights

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- Forward differences. The offset r is the number k−2 of extra unit names. -/
def difference (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | d+1 => fun r => difference f d (r+1) - difference f d r

theorem recenter (f : ℕ → ℝ) (d : ℕ)
    (degree : ∀ r, difference f (d+1) r = 0)
    (signs : ∀ j, j ≤ d → 0 ≤ difference f j 0) :
    ∀ r, 0 ≤ f r := by
  suffices h : ∀ j, j ≤ d+1 → ∀ r, 0 ≤ difference f j r from h 0 (by omega)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => intro r;rw [degree]
  | of_succ j hj ih =>
    intro r
    induction r with
    | zero => exact signs j (by omega)
    | succ r hr =>
      have hh := ih r
      rw [difference] at hh
      exact hr.trans (sub_nonneg.mp hh)

abbrev Coefficients (n : ℕ) := Fin (n+1) → Fin (n+1) → ℕ → ℝ

def partialRow (c : Coefficients n) (i : Fin (n+1)) (h r : ℕ) :=
  ∑ j : Fin (n+1), if j.val ≤ h then c i j r else 0

/-- The polynomial in §11 before multiplication by L/x. -/
def slack (n r : ℕ) (z x : ℝ) :=
  ((r:ℝ)+3)^(n-1) * (x+1+r+z) * Table.v n r z x -
  x * Table.base n r * ((x+1+r+z)^n - Table.diff n r z x)

def FirstEntries (c : Coefficients n) : Prop :=
  ∀ i h, h ≤ n → ∀ j, j ≤ 2*n → 0 ≤ difference (partialRow c i h) j 0

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.recenter
