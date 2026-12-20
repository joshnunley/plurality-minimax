import VoteKept

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

variable {l t : ℕ}

theorem total_chance (p : Dist A) (a : A) (l t : ℕ) : ∑ j, chance p a l t j = 1 := by
  unfold chance mean
  rw [sum_comm]
  simp_rw [←mul_sum,boost_total,mul_one]
  exact sum_mass _ p.total

theorem compare_nn (p : Dist A) (a b : A) (l t : ℕ) : 0 ≤ compareAt p a b l t := by
  have h : chance p a l t a ≤ 1 :=
    (single_le_sum (f:=chance p a l t) (fun j _ => chance_nn p a l t j)
      (mem_univ a)).trans_eq (total_chance p a l t)
  exact add_nonneg (sub_nonneg.mpr h) (chance_nn _ _ _ _ _)

theorem chance_start (hp : Profile p a b) (l : ℕ) : 0 < chance p a l 0 b := by
  simp only [chance,boosted_zero]
  change 0 < law (P A l) p.val b
  have h := sum_le_sum (s:=univ) (fun j _ => win_mono (n:=l) p (hp.2.2.2.1 j))
  rw [sum_law _ _ p.total,sum_const,nsmul_eq_mul] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (Nat.cast_nonneg _)

theorem automatic (p : Dist A) (hne : a ≠ b) (h : l < t) :
    compareAt p a b l t = 0 := by
  have hz (j : A) (hj : a ≠ j) : chance p a l t j = 0 := by
    unfold chance mean
    apply sum_eq_zero
    intro x _
    have hn : j ∉ best (addCount a t (count x)) := by
      intro hmem
      have ht := (survives hj hmem).1
      have hl : count x j ≤ l := (card_filter_le _ _).trans_eq (by simp)
      omega
    have hz : boosted a t x j = 0 := elect_zero _ hn
    exact mul_eq_zero_of_right _ hz
  have ht := total_chance p a l t
  rw [sum_eq_single a (fun j _ hj => hz j hj.symm) (by simp)] at ht
  rw [compareAt,hz b hne,ht,sub_self,add_zero]

/-- The needed comparison of winning probabilities when t ballots are
added to a tied name. It follows, for example, if the weak rival's
winning probability relative to that of b does not increase. -/
def Odds (p : Dist A) (a b : A) (l t : ℕ) :=
  compareAt p a b l t * chance p a l 0 b ≤ chance p a l t b

theorem score_odds (hp : Profile p a b) (h : Odds p a b l t) :
    score p a b l 0 * compareAt p a b l t ≤ score p a b l t := by
  apply le_of_mul_le_mul_right _ (chance_start hp l)
  rw [mul_assoc]
  have hs : 0 ≤ score p a b l 0 := by rw [score_zero];exact gain_positive hp _
  exact (mul_le_mul_of_nonneg_left h hs).trans (tilted_score p hp.1 l t)

theorem reduced_from_odds (hp : Profile p a b) (hn : 9 ≤ n)
    (ht : ∀ l, 5 ≤ l → l ≤ n → 1 ≤ cutoff A l * change (P A l) p (move b a) b)
    (ho : ∀ l t, n = l+t → 0 < t → t ≤ l → Odds p a b l t) : Reduced p a b n := by
  intro s
  obtain ⟨l,t,he,hs,hb,hg⟩ := block hp s
  rw [hs,hb,hg,show (n:ℝ) - t = l by rw [he,Nat.cast_add,add_sub_cancel_right]]
  have hd := cutoff_pos (A:=A) (show 0 < n by omega)
  by_cases hu : l < t
  · rw [automatic p hp.1 hu,mul_zero,←hg]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le) (gain_positive hp _)
  have hh : 5 ≤ l := by omega
  have hz : Odds p a b l t := by
    by_cases h : t = 0
    · rw [h,Odds,compare_zero hp,one_mul]
    exact ho l t he (by omega) (by omega)
  have h0 := scale_tie hp (by omega : 0 < l) (by omega : l ≤ n) (ht l hh (by omega))
  rw [←score_zero,mul_comm (l:ℝ)] at h0
  apply (mul_le_mul_of_nonneg_right h0 (compare_nn p a b l t)).trans
  rw [mul_assoc _ (score p a b l 0)]
  exact mul_le_mul_of_nonneg_left (score_odds hp hz) (mul_nonneg (Nat.cast_nonneg _) hd.le)

end Votes.Phase.Force
#print axioms Votes.Phase.Force.score_odds
#print axioms Votes.Phase.Force.reduced_from_odds

