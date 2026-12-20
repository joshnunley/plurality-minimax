import VoteRatio
import VoteReduction
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

variable {p : Dist A} {a i j : A}

theorem strong_bound {q : Dist A} (ha : Leads p a) (hai : a ≠ i) (h : Raise p q i) :
    pairRate q n i a ≤ rate q n i a :=
  strong_rate q (fun j hj => (h.order hj hai).mpr (ha j))

theorem bottom_bound (hn : 0 < n) (h : Ratios A n) (ha : Leads p a) (hai : a ≠ i)
    (hi : 0 < p.val i) (hj : j ≠ i) (hjmin : ∀ l, 0 < p.val l → p.val j ≤ p.val l) :
    law (plurality (n := n+1)) p.val j * pivot p n a i ≤
      law (plurality (n := n+1)) p.val a * pivot p n i j := by
  rw [mul_comm, mul_comm (law _ _ a)]
  have he : (pure i).val j = 0 := by simp [pure,hj.symm]
  rw [← sub_zero (law _ _ j),← he]
  apply compare_line p hi a j hai
  intro t hit
  let q := along p hi t (Set.Ioo_subset_Icc_self hit)
  have hu : Raise p q i := along_raise p hi hit
  have hl : ∀ l, l ≠ i → 0 < q.val l → q.val j ≤ q.val l := by
    intro l hl hpos
    apply (hu.order hj hl).mpr
    apply hjmin
    obtain ⟨_,hr,_,_,hv⟩ := hu
    rw [hv l hl] at hpos
    exact pos_of_mul_pos_right hpos hr.le
  exact (mul_le_mul_of_nonneg_left (weak_rate hn q hl) (loss_nn p hai.symm)).trans
    ((pair_bound hn h hu hai hj hi (ha j) (ha i)).trans
      (mul_le_mul_of_nonneg_left (strong_bound ha hai hu) (loss_nn p hj)))

theorem sum_bound (hn : 0 < n) (h : Ratios A n) (ha : Leads p a) (hai : a ≠ i)
    (hi : 0 < p.val i) :
    (1-law (plurality (n := n+1)) p.val i) * pivot p n a i ≤
      law (plurality (n := n+1)) p.val a * (-pivot p n i i) := by
  have he : (pure i).val i = 1 := by simp [pure]
  rw [mul_comm, mul_comm (law _ _ a),← he,← neg_sub,mul_neg,←neg_mul]
  apply compare_line p hi a i hai
  intro t hit
  let q := along p hi t (Set.Ioo_subset_Icc_self hit)
  have hu : Raise p q i := along_raise p hi hit
  have hsum := sum_le_sum (s:=univ.erase i) (fun j hj =>
    pair_bound hn h hu hai (mem_erase.mp hj).1 hi (ha j) (ha i))
  have hp : ∑ j ∈ univ.erase i, pivot p n i j = -pivot p n i i := by
    rw [eq_neg_iff_add_eq_zero,sum_erase_add _ _ (mem_univ i),pivot_total]
  have hnn : 0 ≤ -pivot p n i i := by
    rw [← hp]
    exact sum_nonneg fun j hj => loss_nn p (mem_erase.mp hj).1
  rw [←mul_sum,←sum_mul,total_pairs,hp,mul_neg,←neg_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (strong_bound ha hai hu) hnn)

theorem middle (hn : 0 < n) (h : Ratios A n) :
    MiddleTest (plurality (n := n+1) (A := A)) := by
  intro p a i b ha hia hb' hb hmin
  let R := plurality (A := A) (n := n+1)
  have hbi : b ≠ i := fun he => hb.ne (congrArg p.val he)
  have hq : 0 < law R p.val a := by
    by_contra! hx
    have ht : ∑ j, law R p.val j ≤ 0 :=
      sum_nonpos fun j _ => (win_mono p (ha j)).trans hx
    rw [sum_law _ _ p.total] at ht
    exact one_pos.not_ge ht
  have hu : law R p.val i ≤ 1 := dist_le_one
    ⟨_, law_nn R p, sum_law R _ p.total⟩ i
  have hv : law R p.val b * pivot p n a i ≤ law R p.val a * pivot p n b i :=
    (bottom_bound hn h ha hia.symm (hb'.trans hb) hbi hmin).trans
      (mul_le_mul_of_nonneg_left (pivot_order p hbi hb.le) hq.le)
  have hm := middle_algebra hq hu (win_mono p (ha b))
    (show 0 ≤ (n+1 : ℝ) by positivity) (sum_bound hn h ha hia.symm (hb'.trans hb)) hv
  rw [pivot_change, pivot_change]
  rwa [neg_neg] at hm

end Votes.Phase
#print axioms Votes.Phase.middle
