import VoteTwoTrial
import VoteSmallShares
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

namespace Poll
variable [DecidableEq A] [Nontrivial A]
local notation "Pl" => plurality (A := A) (n := n)

theorem scale_guarantee (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d)
    (hc : Real.sqrt n * d ≤ 1/100) :
    Minimax Pl d := by
  intro S B hb p b
  obtain ⟨a,_,ha⟩ := univ.exists_max_image p.val univ_nonempty
  have hl : Leads p a := fun k => ha k (mem_univ _)
  by_cases hw : risk Pl p.val d b ≤ risk Pl p.val d a
  · exact hw.trans (lead_bound hd hb p a hl)
  have h := lt_of_not_ge hw
  have ht := must_be_small p (hl b) h
  let r := Real.sqrt (n:ℝ)
  have hr : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have hs : r^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  change r*d ≤ _ at hc
  have hsum : p.val a + p.val b < 1/10000 := by
    refine ht.trans_le ?_
    have he := mul_self_le_mul_self (mul_nonneg hr.le hd) hc
    rw [← hs,← mul_pow]
    linarith only [he]
  have gap : r*(p.val b - welfare Pl p) ≤ 47/400 := by
    rcases le_or_gt r 1000 with hsmall|hbig
    · have hw0 : 0 ≤ welfare Pl p :=
        sum_nonneg fun k _ => mul_nonneg (p.nn k) (law_nn Pl p k)
      have he : p.val b - welfare Pl p ≤ 1/20000 := by linarith only [hl b,hsum,hw0]
      linarith only [mul_le_mul_of_nonneg_left he hr.le,hsmall]
    have h₁ : d ≤ 1/100000 := by linarith only [hc,mul_le_mul_of_nonneg_right hbig.le hd]
    have h₂ : p.val a - p.val b < d := by
      have hh : law Pl p.val a ≤ 1 :=
        dist_le_one ⟨_,law_nn Pl p,sum_law Pl _ p.total⟩ _
      unfold risk at h
      linarith only [h,mul_le_mul_of_nonneg_left hh hd,mul_nonneg hd (law_nn Pl p b)]
    have hbound : ∀ i, p.val i ≤ 11/200000 := fun i => by linarith only [hl i,h₂,h₁,hsum]
    have hn' : 1000000 ≤ (n:ℝ) := by
      linarith only [hs,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1000) hbig.le]
    have ht' : (n:ℝ)+3*n^2*(11/200000) ≤ (r*(47/400))^4 := by
      rw [mul_pow,show r^4 = (n:ℝ)^2 by rw [← hs];ring]
      linarith only [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) n),hn']
    have ww := selected_control p (plurality_top (n:=n)) b hbound (by positivity) ht'
    apply le_of_mul_le_mul_left _ hr
    rw [← mul_assoc,← sq,hs]
    exact ww
  have hlow := universal_lower hn hd hb
  change 1/8 ≤ r * _ at hlow
  apply le_of_mul_le_mul_left _ hr
  change r*(p.val b - welfare Pl p + d*(1-law Pl p.val b)) ≤ _
  linarith only [hlow,gap,hc,mul_nonneg (mul_nonneg hr.le hd) (law_nn Pl p b)]

end Poll
end Votes
#print axioms Votes.Poll.scale_guarantee
