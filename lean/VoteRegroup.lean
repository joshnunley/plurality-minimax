import VoteBlockBound

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {l h g : ℕ} {x r : ℝ}

theorem shift_parts (hx : 1 ≤ x) (hr : 1 ≤ r) (l h : ℕ) :
    (∑ g ∈ range (q.n+1), q.firstPart x r l h g) +
    (∑ g ∈ range (q.n+1), q.stash x r l (h+1) g) = q.charged x r l h := by
  have hz : q.stash x r l (h+1) 0 = 0 := by simp [stash]
  rw [shift_zero hz (q.stash_top x r l (h+1)),←sum_add_distrib]
  rw [sum_pos_indices q.n (by simp [firstPart,stash])]
  refine sum_congr rfl fun g hg => ?_
  have hp := (mem_Icc.mp hg).1
  rw [firstPart,if_neg (by omega : g ≠ 0),q.stash_shift hx hr l h hp,grouped,mul_add]

theorem block_total (hx : 1 ≤ x) (hr : 1 ≤ r) (hl : 1 ≤ l) (hn : l ≤ q.n) :
    0 ≤ ∑ h ∈ range (q.n+1-l), q.block x r l h := by
  let m := q.n+1-l
  let F := fun h => ∑ g ∈ range (q.n+1), q.stash x r l h g
  have hz : F 0 = 0 := sum_eq_zero fun g _ => q.stash_zero _ _ _ g
  have hm : F m = 0 := sum_eq_zero fun _ hg =>
    q.stash_end _ _ (by unfold m;omega) (Nat.le_of_lt_succ (mem_range.mp hg))
  have ht := sum_le_sum (s:=range m) fun i _ => q.block_floor hx hr hl hn i
  simp only [sum_add_distrib] at ht
  rw [shift_zero hz hm,←sum_add_distrib] at ht
  have hv : (∑ h ∈ range m, q.charged x r l h) ≤ ∑ h ∈ range m, q.block x r l h := by
    refine le_trans (le_of_eq ?_) ht
    exact sum_congr rfl fun i _ => (q.shift_parts hx hr l i).symm
  exact (q.total_grouped hx hr hl (by unfold m;omega : q.n < l+m)).trans hv

theorem det_nonneg (hx : 1 ≤ x) (hr : 1 ≤ r) :
    0 ≤ ∑ k ∈ Icc 1 q.n, ∑ l ∈ Icc 1 q.n, q.detRow x r k l := by
  rw [triangle_range]
  simp_rw [q.block_eq]
  exact sum_nonneg fun l hl => q.block_total hx hr (mem_Icc.mp hl).1 (mem_Icc.mp hl).2

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.det_nonneg

