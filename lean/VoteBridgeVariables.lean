import VoteBridgeInterpolation

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

namespace Deg
open Table

theorem outer_var (k l e : ℕ) (r : ℝ) {z : ℝ → ℝ} (hz : Deg 1 z) :
    Deg l (fun t => outer k l e r (z t)) := by
  unfold outer
  refine Deg.sum (F:=fun j t => if j ≤ k then
    (z t)^j / (j.factorial:ℝ) * U k (l-j) (e+if j=k then 1 else 0) r else 0) ?_
  intro j hj
  by_cases h : j ≤ k
  · simp only [if_pos h,div_eq_mul_inv]
    exact (((hz.pow j).right _).right _).mono (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [if_neg h]
  exact C _

theorem run_var (n : ℕ) (r : ℝ) {z : ℝ → ℝ} (hz : Deg 1 z)
    (f : ℕ → ℕ → ℝ → ℝ)
    (hf : ∀ k h : ℕ, 0 < k → h ≤ k → k+h ≤ n → Deg (k+h) (f k h)) :
    Deg n (fun t => run n r (z t) (fun k h => f k h t)) := by
  refine Deg.sum (F:=fun k t => ∑ h ∈ range (n+1), coef n k h r (z t) * f k h t) ?_
  intro k _
  refine Deg.sum (F:=fun h t => coef n k h r (z t) * f k h t) ?_
  intro h _
  by_cases ht : 0 < k ∧ h ≤ k ∧ k+h ≤ n
  · simp only [coef,if_pos ht]
    have hv := hf k h ht.1 ht.2.1 ht.2.2
    refine Deg.mono (d:=(n-k-h)+(k+h)) ?_ (by omega)
    apply Deg.mul _ hv
    apply Deg.scale
    exact outer_var _ _ _ _ hz
  simp only [coef,if_neg ht,zero_mul]
  exact C _

theorem slack_var (n r : ℕ) {z x : ℝ → ℝ} (hz : Deg 1 z) (hx : Deg 1 x) :
    Deg (n+1) (fun t => slack n r (z t) (x t)) := by
  have hs := ((hx.add (C 1)).add (C (r:ℝ))).add hz
  have hv : Deg n (fun t => v n r (z t) (x t)) := by
    refine run_var n r hz (fun k h t => x t ^ h * (x t*k-h)) ?_
    intro k h hk _ _
    exact ((hx.pow h).mul ((hx.right k).sub (C h))).mono (by omega)
  have hd : Deg n (fun t => diff n r (z t) (x t)) := by
    refine run_var n r hz (fun k h t => x t ^ k - x t ^ h) ?_
    intro k h _ _ _
    exact ((hx.pow k).mono (by omega : k ≤ k+h)).sub ((hx.pow h).mono (by omega))
  exact (((hs.scale _).mul hv).mono (by omega)).sub
    (((hx.right _).mul ((hs.pow n).sub hd)).mono (by omega))

end Deg

def gridValue (c : Coefficients n) (r : ℕ) (z x : ℝ) :=
  x * ∑ i : Fin (n+1), (x-1)^i.val * ∑ j : Fin (n+1), z^j.val * c i j r

theorem grid_x (c : Coefficients n) (r : ℕ) (z : ℝ) :
    Deg (n+1) (gridValue c r z) := by
  refine Deg.mono (d:=1+n) (Deg.mul Deg.id ?_) (by omega)
  refine Deg.sum (F:=fun i : Fin (n+1) => fun x =>
    (x-1)^i.val * ∑ j : Fin (n+1), z^j.val * c i j r) ?_
  intro i _
  exact (((Deg.id.sub (Deg.C 1)).pow i.val).right _).mono (Nat.le_of_lt_succ i.isLt)

theorem grid_z (c : Coefficients n) (r : ℕ) (x : ℝ) :
    Deg (n+1) (fun z => gridValue c r z x) := by
  unfold gridValue
  apply Deg.scale
  refine Deg.sum (F:=fun i : Fin (n+1) => fun z =>
    (x-1)^i.val * ∑ j : Fin (n+1), z^j.val * c i j r) ?_
  intro i _
  apply Deg.scale
  refine Deg.sum (F:=fun j : Fin (n+1) => fun z => z^j.val * c i j r) ?_
  intro j _
  exact ((Deg.id.pow j.val).right _).mono j.isLt.le

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.Deg.slack_var
#print axioms Votes.Phase.Sparse.grid_x
#print axioms Votes.Phase.Sparse.grid_z
