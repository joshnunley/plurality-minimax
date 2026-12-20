import VoteCompression
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

theorem weak_cut {u x s z g q : ℝ} (hu : u ≤ s) (hs : x ≤ s) (hc : 1 ≤ g)
    (hq : x+z*(x-s) ≤ q) (hl : x ≤ u → z ≤ g-1) (hz : z ≤ 1) :
    u ≤ q+g*(s-x) := by
  rcases le_total x u with hx|hx
  · linarith only [hu,hq,mul_le_mul_of_nonneg_right (hl hx) (sub_nonneg.mpr hs)]
  linarith only [hx,hq,mul_le_mul_of_nonneg_right (hz.trans hc) (sub_nonneg.mpr hs)]

theorem weak_comparison {u x s w g q d : ℝ} (hs : x ≤ s) (hw : s ≤ w)
    (hd : 0 ≤ d) (hg : 1 ≤ g) (hc : d ≤ 1/g) (h : u ≤ q+g*(s-x)) :
    x-w+d*(1-q) ≤ d*(1-u) := by
  have hh := (le_div_iff₀ (by linarith : 0 < g)).mp hc
  linarith only [hw,mul_le_mul_of_nonneg_left h hd,mul_le_mul_of_nonneg_right hh
    (sub_nonneg.mpr hs)]

theorem four_weak {x u s : ℝ} (hx : 0 ≤ x) (hu : u ≤ 1/2) 
    (hs' : u ≤ s) (he : x ≤ u) : x*(3-2*x-2*s) ≤ (1+3*u-4*u^2)-1 := by
  have hp := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 3-4*u-2*x by linarith)
  linarith only [hp,mul_nonneg hx (sub_nonneg.mpr hs')]

variable [DecidableEq A] [Nontrivial A]

theorem small_u (A : Type) [Fintype A] [Nontrivial A] : u A ≤ 1/2 := by
  have h : (2:ℝ) ≤ size A := by
    unfold size;exact_mod_cast (show 2 ≤ Fintype.card A from Fintype.one_lt_card)
  rw [u,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

def c4 (u : ℝ) := 1+3*u-4*u^2

theorem c4_pos (A : Type) [Fintype A] [Nontrivial A] : 1 ≤ c4 (u A) := by
  unfold c4
  linarith only [mul_nonneg (u_pos A).le (show 0 ≤ 3-4*u A by linarith [small_u A])]

theorem three_weak (p : Dist A) (i : A) (hs : p.val i ≤ squares p)
    {d : ℝ} (hd : 0 ≤ d) (hc : d ≤ 1/(1+u A)) :
    risk (plurality (n:=3)) p.val d i ≤ bench A d := by
  have hg : 1 ≤ 1+u A := by linarith [u_pos A]
  apply weak_comparison hs (benefit (order3 p)) hd hg hc
  apply weak_cut (z:=p.val i) (spread_nonneg p) hs hg _ _ (dist_le_one p i)
  · rw [three_law];exact le_of_eq (by ring)
  intro hi;linarith

theorem four_weak_risk (p : Dist A) (i : A) (hs : p.val i ≤ squares p)
    {d : ℝ} (hd : 0 ≤ d) (hc : d ≤ 1/(c4 (u A))) :
    risk (plurality (n:=4)) p.val d i ≤ bench A d := by
  apply weak_comparison hs (benefit (order4 p)) hd (c4_pos A) hc
  apply weak_cut (z:=p.val i*(3-2*p.val i-2*squares p)) (spread_nonneg p) hs (c4_pos A)
  · linarith only [four_lower p i]
  · exact four_weak (p.nn _) (small_u A) (spread_nonneg p)
  linarith only [sq_nonneg (4*p.val i-3/2),mul_nonneg (p.nn i) (sub_nonneg.mpr hs)]

end Rival
end Votes
#print axioms Votes.Rival.four_weak_risk
