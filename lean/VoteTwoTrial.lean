import VoteSwapBounds
import VoteControl
import Mathlib.Analysis.Real.Sqrt
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

namespace Poll
variable [DecidableEq A]
def two (a b : A) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) : Dist A where
  val i := ((1+z)/2)*(pure a).val i+((1-z)/2)*(pure b).val i
  nn i := add_nonneg (mul_nonneg (by positivity) ((pure a).nn i))
    (mul_nonneg (by linarith) ((pure b).nn i))
  total := by rw [sum_add_distrib,← mul_sum,← mul_sum,Dist.total,Dist.total];ring

theorem pair_total (p : Dist A) {a b : A} (h : a ≠ b) :
    p.val a + p.val b ≤ 1 := by
  have ht := sum_le_sum_of_subset_of_nonneg (f := p.val) (subset_univ ({a,b} : Finset A))
    (fun _ _ _ => p.nn _)
  rwa [sum_insert (by simp [h]),sum_singleton,p.total] at ht

variable [Nontrivial A]
local notation "Pl" => plurality (A := A) (n := n)

theorem two_lower {z d : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (hd : 0 ≤ d) {B : ℝ}
    {S : Rule A n} (hb : Bounds S d B) {t : ℝ} (ht : 0 ≤ t) (hn : n*z^2 ≤ t^2) :
    (z+d)*(1-t)/2 ≤ B := by
  obtain ⟨a,b,h⟩ := exists_pair_ne A
  let p := two a b z hz hu
  have ha : p.val a = (1+z)/2 := by simp [p,two,pure,h.symm]
  have hb' : p.val b = (1-z)/2 := by simp [p,two,pure,h]
  have hbound (k : A) (hk : k ≠ a) : p.val k ≤ (1-z)/2 := by
    by_cases he : k = b
    · exact le_of_eq (he ▸ hb')
    simp only [p,two,pure,if_neg hk.symm,if_neg (Ne.symm he)]
    linarith only [hu]
  have hl : ∀ j, p.val j ≤ p.val a := by
    intro j
    rcases eq_or_ne j a with h'|h'
    · exact le_of_eq (congrArg p.val h')
    rw [ha]
    exact (hbound j h').trans (by linarith)
  have he := swap_linear (n:=n) p h
  rw [ha,hb',show (1+z)/2 + (1-z)/2 = 1 by ring,
    show (1+z)/2 - (1-z)/2 = z by ring,mul_one] at he
  let q : Dist A := ⟨law Pl p.val,law_nn _ _,sum_law _ _ p.total⟩
  have hq : q.val a - q.val b ≤ t :=
    (le_abs_self _).trans ((sq_le_sq.mp (he.trans hn)).trans_eq (abs_of_nonneg ht))
  have huq : q.val a ≤ (1+t)/2 := by linarith only [hq,pair_total q h]
  have hw : ∑ j, p.val j * q.val j ≤ (1-z)/2 + z*q.val a := by
    have hk (k : A) : p.val k * q.val k ≤
        (1-z)/2*q.val k + if k = a then z*q.val k else 0 := by
      by_cases e : k = a
      · rw [e,ha,if_pos rfl];exact le_of_eq (by ring)
      rw [if_neg e,add_zero]
      exact mul_le_mul_of_nonneg_right (hbound k e) (q.nn k)
    have hs := sum_le_sum (s:=univ) (fun k _ => hk k)
    simpa only [sum_add_distrib,← mul_sum,q.total,mul_one,sum_ite_eq',mem_univ,if_true] using hs
  apply le_trans _ (lead_bound hd hb p a hl)
  change _ ≤ p.val a - ∑ j, p.val j * q.val j + d * (1 - q.val a)
  rw [ha]
  linarith only [hw, mul_le_mul_of_nonneg_left huq (add_nonneg hz hd)]

theorem universal_lower (hn : 0 < n) {d B : ℝ} (hd : 0 ≤ d)
    {S : Rule A n} (hb : Bounds S d B) : 1/8 ≤ Real.sqrt n * (B-d/4) := by
  have h1 : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h0 : 0 < Real.sqrt (n:ℝ) := by linarith
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have hh := two_lower (z:=1/(2*Real.sqrt n)) (t:=1/2) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) hd hb (by norm_num) (by
      rw [div_pow,← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_pow, hs]
      exact le_of_eq (by ring))
  field_simp at hh
  linarith only [hh]

end Poll
end Votes
#print axioms Votes.Poll.universal_lower
