import VoteBinaryPower
open Finset Function
noncomputable section
namespace Votes
namespace Binary
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
variable {a b : A}

variable [Nonempty A]
open Ray

theorem derivative_on_line (R : Rule A n) (i : A) {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1) :
    HasDerivAt (fun t => law R (lead i t) i)
      (change R (lineDist i z hl hu) (fun j => (pure i).val j - u A) i) z := by
  have hd (k : A) : HasDerivAt (fun t => lead i t k) ((pure i).val k - u A) z := by
    simpa only [one_mul,lead] using!
      (((hasDerivAt_id' z).mul_const ((pure i).val k - u A)).const_add (u A))
  refine HasDerivAt.fun_sum (A := fun x t => mass (lead i t) x * (R x).val i)
    fun x _ => HasDerivAt.mul_const ?_ _
  refine (HasDerivAt.fun_finsetProd (u:=univ)
    (f:=fun k t => lead i t (x k)) (f':=fun k => (pure i).val (x k) - u A)
    (fun k _ => hd _)).congr_deriv ?_
  simp only [lineDist, smul_eq_mul]

theorem law_slope (hm : Fintype.card A = 2) (h : a ≠ b) {z : ℝ}
    (hl : 0 ≤ z) (hu : z ≤ 1) (n : ℕ) :
    HasDerivAt (fun t => law (P A (n+1)) (lead a t) a)
      ((1-z^2)^(n/2) * ((n+1:ℝ)/2*influence a b n 0)) z := by
  apply (derivative_on_line _ _ hl hu).congr_deriv
  rw [derivative_added, pair_sum hm h]
  have he :
      added (lineDist a z hl hu) n a a - added (lineDist a z hl hu) n b a =
      (1-z^2)^(n/2)*influence a b n 0 := by
    rw [← influence_eq hm h, added, added,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => (mul_sub _ _ _).symm
  simp only [pure,if_neg h, if_true, half hm]
  linarith only [congrArg (fun w => (n+1:ℝ)*w) he]

variable [Nontrivial A]

theorem response_slope (hm : Fintype.card A = 2) {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 1) (n : ℕ) :
    HasDerivAt (response (P A (n+1))) ((1-z^2)^(n/2)*slope A (n+1)) z := by
  obtain ⟨a,b,h⟩ := exists_pair_ne A
  let c := u A * (((n+1:ℝ)/2*influence a b n 0)+((n+1:ℝ)/2*influence b a n 0))
  have hh (t : ℝ) (ht : 0 ≤ t) (hu' : t ≤ 1) :
      HasDerivAt (response (P A (n+1))) ((1-t^2)^(n/2)*c) t := by
    have he : response (P A (n+1)) =
        fun v => u A * (law (P A (n+1)) (lead a v) a + law (P A (n+1)) (lead b v) b) := by
      funext v;rw [response,pair_sum hm h]
    rw [he]
    apply (((law_slope hm h ht hu' n).add (law_slope hm h.symm ht hu' n)).const_mul (u A)).congr_deriv
    unfold c
    ring
  have hc := (hh 0 le_rfl zero_le_one).unique (response_deriv _)
  rw [(advantage_eq_iff _).mpr plurality_top] at hc
  norm_num at hc
  rw [← hc]
  exact hh z hl hu

end Binary
end Votes
#print axioms Votes.Binary.response_slope
