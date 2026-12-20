import VoteExtremal
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

def tilt (p v : A → ℝ) (x : Sample A n) :=
  ∑ k, (∏ l ∈ univ.erase k, p (x l)) * v (x k)

def bend (p v w : A → ℝ) (x : Sample A n) :=
  ∑ k, ∑ l ∈ univ.erase k,
    (∏ r ∈ (univ.erase k).erase l, p (x r)) * w (x l) * v (x k)

omit [DecidableEq A] [Fintype A] [Nontrivial A] in
theorem bend_symm (p v w : A → ℝ) (x : Sample A n) :
    bend p v w x = bend p w v x := by
  unfold bend
  have h (k : Fin n) : univ.erase k = univ.filter (fun l => l ≠ k) := by ext; simp
  simp only [h,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [← h]
  rw [erase_right_comm]
  by_cases e : j = l
  · subst j; simp
  rw [if_pos e,if_pos (Ne.symm e)]
  ring

omit [DecidableEq A] [Nontrivial A] in
theorem tilt_deriv (p : Dist A) (v w : A → ℝ) (x : Sample A n) :
    HasDerivAt (fun t => tilt (shift p w t) v x) (bend p.val v w x) 0 := by
  refine HasDerivAt.fun_sum (A:=fun k t => (∏ l ∈ univ.erase k,shift p w t (x l))*v (x k))
    fun k _ => ?_
  rw [←sum_mul]
  refine HasDerivAt.mul_const ?_ _
  refine (HasDerivAt.fun_finsetProd (u:=univ.erase k)
    (f:=fun l t => shift p w t (x l)) (f':=fun l => w (x l))
    (fun l _ => shift_deriv p w (x l))).congr_deriv ?_
  simp only [shift_zero,smul_eq_mul]

def markAt (n : ℕ) (i : A) (v z : A → ℝ) :=
  ∑ x : Sample A n, tilt z v x * (plurality x).val i

def mixed (n : ℕ) (i : A) (p : Dist A) (v w : A → ℝ) :=
  ∑ x : Sample A n, bend p.val v w x * (plurality x).val i

theorem mixed_deriv (p : Dist A) (i : A) (v w : A → ℝ) :
    HasDerivAt (fun t => markAt n i v (shift p w t)) (mixed n i p v w) 0 :=
  HasDerivAt.fun_sum (A:=fun x t => tilt (shift p w t) v x * (plurality x).val i)
    fun x _ => (tilt_deriv p v w x).mul_const _

def ballot (n : ℕ) (i : A) (v : A → ℝ) (x : Sample A n) :=
  ∑ l, v l * (plurality (addVote l x)).val i

theorem mark_eq (i : A) (v z : A → ℝ) :
    markAt (n+1) i v z = (n+1:ℝ) * ∑ x : Sample A n, mass z x * ballot n i v x := by
  have h (k : Fin (n+1)) :
      ∑ x : Sample A (n+1), (∏ l ∈ univ.erase k, z (x l)) *
        v (x k) * (plurality x).val i = ∑ x : Sample A n, mass z x * ballot n i v x := by
    unfold ballot
    simp_rw [mul_sum]
    symm
    rw [sum_comm,←Fintype.sum_prod_type' (f:= fun a x => mass z x * (v a * (plurality (addVote a x)).val i))]
    refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (n+1) => A) k) _ _ fun y => ?_
    change _ = (∏ l ∈ univ.erase k, z (k.insertNth (α := fun _ => A) y.1 y.2 l)) *
      v (k.insertNth (α := fun _ => A) y.1 y.2 k) * (plurality (k.insertNth (α := fun _ => A) y.1 y.2)).val i
    rw [erase_mass,Fin.insertNth_apply_same]
    simp only [plurality,winners_insert]
    ring
  unfold markAt tilt
  simp_rw [sum_mul]
  rw [sum_comm]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem partial_eq (i a : A) (z : A → ℝ) :
    markAt (n+1) i (move i a) z = transferAt n i a z := by
  rw [mark_eq]
  simp [transferAt,ballot,move,sub_mul,sum_sub_distrib,pure,ite_mul,mul_sub]

end Votes.Phase
#print axioms Votes.Phase.bend_symm
#print axioms Votes.Phase.partial_eq
