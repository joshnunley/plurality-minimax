import VoteFactor
import VoteRivalWeak
import VoteSecant
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

open Ray
variable [DecidableEq A] [Nontrivial A]

theorem factor3 (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] :
    Shape A 3 (1-u A) 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  intro z hz
  rw [on_ray i hz.1 hz.2,three_ray i hz.1 hz.2]
  unfold win3 front poly;ring

theorem factor4 (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] :
    Shape A 4 (2-c4 (u A)) ((1-u A)*(2-4*u A)) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  intro z hz
  rw [on_ray i hz.1 hz.2,four_ray i hz.1 hz.2]
  unfold win4 front poly c4;ring

theorem cut3 (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] :
    cutoff A 3 = 1/(1+u A) := by rw [shape_cut (factor3 A)];ring

theorem cut4 (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] :
    cutoff A 4 = 1/c4 (u A) := by rw [shape_cut (factor4 A),sub_sub_cancel]

omit [DecidableEq A] [Nontrivial A] in
theorem above_square (p : Dist A) (i : A) (hs : squares p < p.val i) :
    p.val i < 1 := by
  have he : (p.val i)^2 ≤ squares p :=
    single_le_sum (f:=fun j => (p.val j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith [p.nn i]

theorem worst_lower {p : Dist A} {i : A} {d h : ℝ} (hw : Worst (P A n) d p i)
    (hl : 0 ≤ h) (hu : h ≤ 1) :
    (d+h)*(1-law (P A n) (lead i h) i) ≤ risk (P A n) p.val d i := by
  rw [← lead_risk]
  exact hw (lineDist i h hl hu) i

theorem exclusion3 (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] : Exclusion A 3 := by
  intro d hd hc p i hw he
  rw [cut3] at hc
  have hi := lt_of_not_ge (fun h => he.not_ge (three_weak p i h hd hc))
  obtain ⟨z,hz,hu,hs,hl,hq⟩ := compress hi
  refine ⟨z,⟨hz,hu⟩,hq (hl.eq_or_lt.resolve_right ?_)⟩
  intro ht
  have hb := (worst_lower hw hz.le hu.le).trans (compare (order3 p) i hs (above_square p i hi) d)
  unfold P at hb
  rw [three_ray i hz.le hu.le,win3_formula p i hs] at hb
  exact hb.not_gt (mul_lt_mul_of_pos_left
    (sub_lt_sub_left (win3_mono hz.le hu ht (dist_le_one p i)) 1) (add_pos_of_nonneg_of_pos hd hz))

theorem exclusion4 (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] : Exclusion A 4 := by
  intro d hd hc p i hw he
  rw [cut4] at hc
  have hi := lt_of_not_ge (fun h => he.not_ge (four_weak_risk p i h hd hc))
  obtain ⟨z,hz,hu,hs,hl,hq⟩ := compress hi
  have hg := above_square p i hi
  have hb := (compare (order4 p) i hs hg d).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (win4_lower p i hs) 1) (add_nonneg hd hz.le))
  rcases le_total z (2/3) with hv|hv
  · refine ⟨z,⟨hz,hu⟩,hq (hl.eq_or_lt.resolve_right ?_)⟩
    intro ht
    have ht' := (worst_lower hw hz.le hu.le).trans hb
    unfold P at ht'
    rw [four_ray i hz.le hu.le] at ht'
    exact ht'.not_gt (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (win4_mono hz.le hv ht) 1) (add_pos_of_nonneg_of_pos hd hz))
  have hm : p.val i ≤ (1+z)/2 := by
    by_contra! hx
    have hx' := mul_pos (sub_pos.mpr hg) (show 0 < 2*p.val i-1-z by linarith)
    have hk : ∑ j ∈ univ.erase i, p.val j^2 ≤ ∑ j ∈ univ.erase i, (1-p.val i)*p.val j := by
      apply sum_le_sum
      intro j hj
      have hn := (mem_erase.mp hj).1
      have hs' := sum_le_sum_of_subset_of_nonneg (f:=p.val) (subset_univ ({j,i} : Finset A))
        (fun _ _ _ => p.nn _)
      rw [sum_insert (by simp [hn]),sum_singleton,p.total] at hs'
      rw [sq];exact mul_le_mul_of_nonneg_right (by linarith) (p.nn _)
    rw [sum_erase_eq_sub (mem_univ _),← mul_sum,sum_erase_eq_sub (mem_univ _),p.total] at hk
    unfold squares at hs
    linarith only [hk,hx',hs]
  have ht := (worst_lower hw (h:=1/2) (by norm_num) (by norm_num)).trans hb
  unfold P at ht
  rw [four_ray i (by norm_num) (by norm_num)] at ht
  exact False.elim (ht.not_gt (upper_trial hd (u_pos A).le (u_lt_one A) hv hu hl hm))

end Rival
end Votes
#print axioms Votes.Rival.exclusion3
#print axioms Votes.Rival.exclusion4
#print axioms Votes.Rival.cut4
