import VoteBridgeVariables

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- All evaluations in the two input tests are on bounded integer grids.
The direct checker compares the entire coefficient arrays, a stronger test
than equality only on the indicated grid. -/
def GridIdentity (L : ℕ) (c : Coefficients n) : Prop :=
  ∀ r : ℕ, r ≤ 2*n → ∀ z x : ℕ, z ≤ n+1 → x ≤ n+1 →
    L * slack n r z x = gridValue c r z x

def PackedChecks (n : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ c : Coefficients n, GridIdentity L c ∧ FirstEntries c

theorem grid_real {L : ℕ} {c : Coefficients n} (he : GridIdentity L c)
    (r : ℕ) (hr : r ≤ 2*n) (z x : ℝ) :
    L * slack n r z x = gridValue c r z x := by
  refine Deg.grid_eq ((Deg.slack_var n r Deg.id (Deg.C x)).scale (L:ℝ))
    (grid_z c r x) ?_ z
  intro j hj
  exact Deg.grid_eq ((Deg.slack_var n r (Deg.C j) Deg.id).scale (L:ℝ))
    (grid_x c r j) (fun i hi => he r hr j i hj hi) x

theorem diff_grid (f g : ℕ → ℝ) (d r : ℕ)
    (he : ∀ j, j ≤ r+d → f j = g j) : difference f d r = difference g d r := by
  induction d generalizing r with
  | zero => exact he r (by omega)
  | succ d ih =>
    simp only [difference]
    rw [ih (r+1) (fun j hj => he j (by omega)),ih r (fun j hj => he j (by omega))]

theorem diff_scale (f : ℕ → ℝ) (a : ℝ) (d r : ℕ) :
    difference (fun j => a*f j) d r = a*difference f d r := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simp only [difference,ih,mul_sub]

theorem diff_sum {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ) (d r : ℕ) :
    difference (fun j => ∑ i, f i j) d r = ∑ i, difference (f i) d r := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simp only [difference,ih,sum_sub_distrib]

theorem diff_prefix (c : Coefficients n) (i : Fin (n+1)) (h d r : ℕ) :
    difference (partialRow c i h) d r =
      ∑ j : Fin (n+1), if j.val ≤ h then difference (c i j) d r else 0 := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    simp only [difference,ih,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp

theorem signed_grid {c : Coefficients n} (hs : FirstEntries c)
    {z x : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (hx : 1 ≤ x)
    (d : ℕ) (hd : d ≤ 2*n) :
    0 ≤ difference (fun r => gridValue c r z x) d 0 := by
  unfold gridValue
  rw [diff_scale]
  apply mul_nonneg (zero_le_one.trans hx)
  rw [diff_sum (fun i : Fin (n+1) => fun r =>
    (x-1)^i.val * ∑ j : Fin (n+1), z^j.val * c i j r)]
  refine sum_nonneg fun i _ => ?_
  rw [diff_scale,diff_sum (fun j : Fin (n+1) => fun r => z^j.val * c i j r)]
  apply mul_nonneg (pow_nonneg (sub_nonneg.mpr hx) _)
  simp only [diff_scale]
  refine prefix_sum (fun j => difference (c i j) d 0) Fin.val hz hu (m:=n)
    (fun j => Nat.le_of_lt_succ j.isLt) ?_
  intro h hh
  rw [←diff_prefix]
  exact hs i h hh d hd

theorem core_of_grid (hn : 0 < n) (cert : PackedChecks n) : Table.Core n := by
  obtain ⟨L,hL,c,he,hs⟩ := cert
  intro r z x hz hu hx
  apply sub_nonneg.mp
  change 0 ≤ slack n r z x
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hL : (0:ℝ) < L)
  refine recenter (fun a => L * slack n a z x) (2*n)
    ((Deg.normalized n z x L hn).vanishes) ?_ r
  intro d hd
  rw [diff_grid _ (fun k => gridValue c k z x) d 0
    (fun j hj => grid_real he j (by omega) z x)]
  exact signed_grid hs hz hu hx d hd

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.grid_real
#print axioms Votes.Phase.Sparse.diff_grid
#print axioms Votes.Phase.Sparse.diff_prefix
#print axioms Votes.Phase.Sparse.signed_grid
#print axioms Votes.Phase.Sparse.core_of_grid
