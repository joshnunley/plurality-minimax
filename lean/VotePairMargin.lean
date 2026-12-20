import VotePairHalf

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem second_from_halves (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 83 ≤ n) (hm : 2*n ≤ Fintype.card A) (hu : Fintype.card A ≤ 4*n) :
    191/100 ≤ maxMean (uniform A) n - gapMean A n := by
  obtain ⟨W,_,hw⟩ := exists_subset_card_eq (s:=(univ : Finset A))
    (n:=Fintype.card A/2) (by rw [card_univ];omega)
  have hc : Fintype.card A/2 ≤ Wᶜ.card := by rw [card_compl,hw];omega
  have h := avg_le (uniform A) (fun x : Sample A n => second_from_pairs x W)
  rw [const_avg,add_avg,add_avg,mul_avg,mul_avg] at h
  have he : avg (uniform A) (fun x : Sample A n => (peak x:ℝ) - topGap x) =
      maxMean (uniform A) n - gapMean A n := by
    simp only [avg,maxMean,mean,unifMean,gapMean,mul_sub,sum_sub_distrib]
  rw [he] at h
  change 2 ≤ maxMean (uniform A) n - gapMean A n +
    (2 * capProb (uniform A) W n 1 + 2 * capProb (uniform A) Wᶜ n 1) at h
  linarith only [h,half_no_pair W hn hm hu hw.ge,half_no_pair Wᶜ hn hm hu hc]

theorem margin_twice (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 83 ≤ n) (hm : 2*n ≤ Fintype.card A) (hu : Fintype.card A ≤ 4*n) :
    MarginBound A n (37/20) := by
  have h₁ : (2:ℝ)*n ≤ size A := by unfold size;exact_mod_cast hm
  have hv := (mul_le_mul_of_nonneg_right h₁ (u_pos A).le).trans_eq (size_u A)
  have he : slope A n = maxMean (uniform A) n - n*u A := rfl
  have hs : 141/100 + gapMean A n ≤ slope A n := by
    linarith only [second_from_halves A hn hm hu,hv,he]
  apply margin_from_ratio (by omega) (by norm_num)
  by_contra! h
  have hg : 1198/1000 < gapMean A n := by linarith only [hs,h]
  have hw : 2608/1000 < slope A n := by linarith only [hs,hg]
  have hp := mul_pos (sub_pos.mpr hw) (sub_pos.mpr hg)
  linarith only [he,hv,hp,hg,hw,margin_simple A (by omega : 0 < n),
    mul_nonneg (u_pos A).le (gap_nn A n)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.second_from_halves
#print axioms Votes.Phase.Sparse.margin_twice

