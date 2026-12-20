import VoteCovLaw

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def balance (p : Dist A) (a b : A) (s : Fin n → Bool) :=
  1 - win p a s a + win p a s b

theorem center {q : Dist A} (hq : q.val = mix a r p.val) (ha : 0 < q.val a) (n : ℕ) :
    ∑ s : Fin n → Bool, coeff r s * (times s-(1-r)*n) = 0 := by
  have he := sum_congr (s₁:=univ) rfl (fun j _ => weighted_law hq j n)
  rw [sum_comm,←sum_mul,total_change _ (toward_tangent ha),zero_mul] at he
  simp only [←mul_sum,win_sum,mul_one] at he
  exact he

/-- Positive covariance of the number of unforced votes with the
comparison factor. This uses the sign of the derivative along the
mixture, and does not require termwise monotonicity for fixed samples. -/
theorem covariance {q : Dist A} (hn : 0 < n) (hp : Profile p a b)
    (hq : q.val = mix a r p.val) (hr : 0 < r) (hu : r ≤ 1) :
    (n:ℝ)*r * (1-law (P A n) q.val a + law (P A n) q.val b) ≤
      ∑ s : Fin n → Bool, coeff r s * ((n:ℝ)-times s) * balance p a b s := by
  have hl : Leads q a := mixed_lead hq hr hu (fun j => by rw [hp.2.2.1]; exact hp.2.2.2.1 j)
  have ha : 0 < q.val a := by
    rw [hq,mix,hp.2.2.1]
    exact add_pos_of_pos_of_nonneg (mul_pos hr hp.2.1)
      (mul_nonneg (sub_nonneg.mpr hu) (Dist.nn _ _))
  have h₁ : (∑ s : Fin n → Bool, coeff r s * (times s-(1-r)*n) * balance p a b s) ≤ 0 := by
    simp only [balance,mul_add,mul_sub _ (1:ℝ),mul_one,sum_add_distrib,sum_sub_distrib]
    rw [center hq ha,weighted_law hq,weighted_law hq]
    exact add_nonpos (sub_nonpos.mpr (mul_nonneg (change_sign hn hl ha) (sub_nonneg.mpr hu)))
      (mul_nonpos_of_nonpos_of_nonneg (toward_sign (transfers hn) hl _ hp.1.symm)
        (sub_nonneg.mpr hu))
  have h₂ : 1-law (P A n) q.val a + law (P A n) q.val b =
      ∑ s : Fin n → Bool, coeff r s * balance p a b s := by
    rw [hq,mix_law,mix_law,←coeff_sum n r,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold balance
    ring
  rw [h₂,mul_sum]
  apply le_trans (le_add_of_nonneg_right (neg_nonneg.mpr h₁))
  rw [←sub_eq_add_neg]
  rw [←sum_sub_distrib]
  exact sum_le_sum fun s _ => le_of_eq (by ring)

end Votes.Phase.Force
#print axioms Votes.Phase.Force.covariance

