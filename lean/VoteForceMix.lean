import VoteForceDerivative

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

theorem mix_law (p : Dist A) (a : A) (r : ℝ) (j : A) :
    law (P A n) (mix a r p.val) j =
    ∑ s : Fin n → Bool, coeff r s * win p a s j :=
  mix_sum p.total a r fun x : Sample A n => (plurality x).val j

theorem coeff_sum (n : ℕ) (r : ℝ) : ∑ s : Fin n → Bool, coeff r s = 1 := by
  rw [show (∑ s : Fin n → Bool, coeff r s) =
      ∏ _ : Fin n, ∑ v : Bool, (if v then 1-r else r) from
      (Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
        (fun _ v => if v then 1-r else r)).symm]
  simp

/-- An inequality for each fixed choice of forced positions on the
original ballot space, evaluated at a tie of a and b. -/
def Check (p : Dist A) (a b : A) (n : ℕ) :=
  ∀ s : Fin n → Bool,
    p.val b * (1 - win p a s a + win p a s b) ≤ cutoff A n * gain p a s b

theorem mix_le {q : Dist A} (hb : 0 < p.val b) (he : p.val a = p.val b)
    (hq : q.val = mix a r p.val) (hr : 0 < r) (hu : r ≤ 1) (ht : Check p a b n) :
    1 - law (P A n) q.val a + law (P A n) q.val b ≤
      cutoff A n * (r * change (P A n) q (move b a) b) := by
  apply le_of_mul_le_mul_left _ hb
  have hlaw (j : A) : law (P A n) q.val j = ∑ s : Fin n → Bool, coeff r s * win p a s j :=
    hq.symm ▸ mix_law p a r j
  rw [hlaw,hlaw,show p.val b * (cutoff A n * (r * change (P A n) q (move b a) b)) =
    cutoff A n * (r * p.val b * change (P A n) q (move b a) b) by ring,
    mix_change hb he hq,←coeff_sum n r,←sum_sub_distrib,←sum_add_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun s _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (ht s) (coeff_nn hr.le hu s)]

theorem mix_test {q : Dist A} (hn : 0 < n) (hb : 0 < p.val b) (he : p.val a = p.val b)
    (hq : q.val = mix a r p.val) (hr : 0 < r) (hu : r ≤ 1) (ht : Check p a b n)
    (hqb : 0 < q.val b) (hab : q.val b < q.val a) :
    1 - law (P A n) q.val a + law (P A n) q.val b <
      (cutoff A n + (q.val a-q.val b)) * change (P A n) q (move b a) b := by
  have hp : 0 < change (P A n) q (move b a) b := by
    rw [reverse_change];exact neg_pos.mpr ((transfers hn).strict q a b hqb hab)
  apply (mix_le hb he hq hr hu ht).trans_lt
  rw [←mul_assoc]
  apply mul_lt_mul_of_pos_right _ hp
  exact (mul_le_of_le_one_right (cutoff_pos hn).le hu).trans_lt
    (lt_add_of_pos_right _ (sub_pos.mpr hab))

end Votes.Phase.Force
#print axioms Votes.Phase.Force.mix_test

