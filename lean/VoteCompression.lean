import VoteRivalProjection
import VoteRivalCov
import VoteFourLaw
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

def win3 (x h : ℝ) := x+x*(1-x)*h
def win4 (x h : ℝ) := x+x*(1-x)*h*(3+2*h-4*x)

variable [DecidableEq A] [Nonempty A]

theorem order3 (p : Dist A) : Ordered p (law (plurality (n:=3)) p.val) := by
  exact ⟨fun i => 1+p.val i-squares p,three_law p,fun i j h => by dsimp;linarith⟩

theorem order4 (p : Dist A) : Ordered p (law (plurality (n:=4)) p.val) := by
  exact ⟨fun i => Four.chance p + Four.inc (p.val i),Four.four_law p,
    fun i j h => by dsimp;linarith only [Four.ordered p i j h]⟩

omit [DecidableEq A] [Nonempty A] in
theorem cubes (p : Dist A) (y : ℝ) :
    ∑ j, p.val j * (p.val j-y)^2 =
      (∑ j, p.val j^3)-2*y*squares p+y^2 := by
  have he (j : A) : p.val j * (p.val j-y)^2 =
      p.val j^3-2*y*p.val j^2+y^2*p.val j := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,p.total,mul_one]
  rfl

theorem win3_formula (p : Dist A) (i : A) {h : ℝ}
    (hs : squares p = p.val i - (1-p.val i)*h) :
    law (plurality (n:=3)) p.val i = win3 (p.val i) h := by
  rw [three_law,hs,win3]
  ring

theorem win4_formula (p : Dist A) (i : A) {h : ℝ}
    (hs : squares p = p.val i - (1-p.val i)*h) :
    law (plurality (n:=4)) p.val i =
    win4 (p.val i) h +
      2*p.val i*(∑ j ∈ univ.erase i, p.val j*(p.val j-(p.val i-h))^2) := by
  rw [Four.four_law,Four.inc,sum_erase_eq_sub (mem_univ _),cubes,win4]
  have ht := Four.normalized p
  rw [hs] at ht ⊢
  linarith only [congrArg (fun z => p.val i*z) ht]

theorem win4_lower (p : Dist A) (i : A) {h : ℝ}
    (hs : squares p = p.val i - (1-p.val i)*h) :
    win4 (p.val i) h ≤ law (plurality (n:=4)) p.val i := by
  rw [win4_formula p i hs]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (p.nn i))
    (sum_nonneg fun j _ => mul_nonneg (p.nn j) (sq_nonneg _)))

theorem three_ray (i : A) {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1) :
    law (plurality (n:=3)) (lead i h) i = win3 (front (u A) h) h := by
  let p := lineDist i h hl hu
  have he : p.val i = front (u A) h := head i h
  change law _ p.val _ = _
  rw [win3_formula p i (h:=h) (by rw [he];exact square_ray i hl hu),he]

theorem four_ray (i : A) {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1) :
    law (plurality (n:=4)) (lead i h) i = win4 (front (u A) h) h := by
  let p := lineDist i h hl hu
  have he : p.val i = front (u A) h := head i h
  have hz : ∑ j ∈ univ.erase i, p.val j*(p.val j-(p.val i-h))^2 = 0 := by
    apply sum_eq_zero
    intro j hj
    have hji := (mem_erase.mp hj).1
    have hs : p.val j = p.val i - h := by
      rw [he]
      simp [p,lineDist,lead,pure,hji.symm,front]
      ring
    rw [hs,sub_self];ring
  change law _ p.val _ = _
  rw [win4_formula p i (h:=h) (by rw [he];exact square_ray i hl hu),hz,mul_zero,add_zero,he]

theorem four_lower (p : Dist A) (i : A) :
    p.val i + p.val i*(p.val i-squares p)*(3-2*p.val i-2*squares p) ≤
      law (plurality (n:=4)) p.val i := by
  have hs := sum_nonneg (s:=univ) (fun j _ => mul_nonneg (p.nn j) (sq_nonneg (p.val j-squares p)))
  rw [cubes] at hs
  rw [Four.four_law,Four.inc]
  linarith only [mul_nonneg (p.nn i) hs,congrArg (fun z => p.val i*z) (Four.normalized p)]

end Rival
end Votes
#print axioms Votes.Rival.four_ray
#print axioms Votes.Rival.win4_lower
