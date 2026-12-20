import VoteRate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

open Set
def line (p : Dist A) (i : A) (t : ℝ) := shift p (toward p i) t

def along (p : Dist A) {i : A} (hi : 0 < p.val i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Dist A where
  val := line p i t
  total := shift_total (toward_tangent hi) t
  nn j := by
    change 0 ≤ p.val j + t * ((pure i).val j - p.val j)
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (p.nn j),mul_nonneg ht.1 ((pure i).nn j)]

omit [Nonempty A] in
theorem line_one (p : Dist A) (i : A) : line p i 1 = (pure i).val := by
  ext j; simp [line,shift,toward]

omit [Nonempty A] in
theorem line_zero (p : Dist A) (i : A) : line p i 0 = p.val := shift_zero _ _

theorem line_deriv (p : Dist A) {i : A} (hi : 0 < p.val i) (j : A)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => law (plurality (n := n+1)) (line p i z) j)
      (-((n+1:ℝ)/(1-t)) * rate (along p hi t (Ioo_subset_Icc_self ht)) n i j) t := by
  let q := along p hi t (Ioo_subset_Icc_self ht)
  let P := plurality (A:=A) (n:=n+1)
  have he : (fun x => law P (line p i (x+t)) j) =
      (fun x => law P (shift q (toward p i) x) j) := by
    funext x
    suffices h : line p i (x+t) = shift q (toward p i) x by rw [h]
    funext b
    simp only [line,shift,q,along]
    ring
  have hd := law_deriv P q (toward p i) j
  rw [← he] at hd
  have ht' := (hasDerivAt_id' t).sub_const t
  have h := HasDerivAt.comp t (h := fun x : ℝ => x-t) (show HasDerivAt (fun x => law P (line p i (x+t)) j)
    (change P q (toward p i) j) (t-t) by rwa [sub_self]) ht'
  have hv : toward p i = (fun b => (1-t)⁻¹ * toward q i b + 0 * toward q i b) := by
    funext b
    rw [zero_mul,add_zero]
    apply mul_left_cancel₀ (sub_pos.mpr ht.2).ne'
    rw [mul_inv_cancel_left₀ (sub_pos.mpr ht.2).ne']
    simp only [toward,q,along,line,shift]
    ring
  simp only [Function.comp_def,sub_add_cancel,mul_one] at h
  apply h.congr_deriv
  rw [hv,change_mix,zero_mul,add_zero]
  unfold P
  rw [pure_change]
  change _ = -((n+1:ℝ)/(1-t)) * rate q n i j
  ring

theorem compare_line (p : Dist A) {i : A} (hi : 0 < p.val i) (a j : A)
    (ha : a ≠ i) {x y : ℝ}
    (h : ∀ t (ht : t ∈ Ioo (0:ℝ) 1), let q := along p hi t (Ioo_subset_Icc_self ht)
      x * rate q n i j ≤ y * rate q n i a) :
    x * (law (plurality (n := n+1)) p.val j - (pure i).val j) ≤ y * law (plurality (n := n+1)) p.val a := by
  let Q := fun j z => law (plurality (n := n+1)) (line p i z) j
  let F := fun z => x * Q j z - y * Q a z
  have hc : Continuous F := by
    unfold F Q law mass line shift
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    ((line_deriv (n:=n) p hi j ht).const_mul x).sub ((line_deriv (n:=n) p hi a ht).const_mul y)
  have hm : MonotoneOn F (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [show deriv F t = _ from (hd t ht).deriv]
    have hg : 0 ≤ ((n+1:ℝ)/(1-t)) := div_nonneg (by positivity) (sub_nonneg.mpr ht.2.le)
    linarith only [mul_le_mul_of_nonneg_left (h t ht) hg]
  have he := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hz (r : A) (hr : r ≠ i) : Q r 1 = 0 := by
    unfold Q
    rw [line_one]
    exact inactive (Nat.succ_pos _) _ (by simp [pure,hr.symm])
  have hq : Q j 1 = (pure i).val j := by
    by_cases e : j = i
    · subst j
      have hs : ∑ r, Q r 1 = 1 := by unfold Q; rw [line_one]; exact sum_law _ _ (pure i).total
      rw [sum_eq_single i (fun r _ hr => hz r hr) (by simp)] at hs
      simpa [pure] using hs
    rw [hz j e]; simp [pure,Ne.symm e]
  unfold F at he
  rw [hz a ha,hq,mul_zero,sub_zero] at he
  unfold Q at he
  rw [line_zero] at he
  linarith only [he]

end Votes.Phase
#print axioms Votes.Phase.compare_line
