import VoteMarked
import VoteFourth
open Finset Function
noncomputable section
namespace Votes
namespace Four
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

theorem hit_count (x : Sample A (n+1)) (i : A) :
    (∑ k : Fin (n+1), if x k = i then (plurality x).val i / count x i else (0:ℝ)) =
      (plurality x).val i := by
  by_cases he : (plurality x).val i = 0
  · simp [he]
  have hc : (count x i : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr ((positive_peak (Nat.succ_pos n) x).trans_eq
      (plurality_top x i he).symm)).ne'
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change (count x i : ℝ)*_ = _
  field_simp

theorem one_hit (p : Dist A) (i : A) (k : Fin (n+1)) :
    ∑ x : Sample A (n+1), mass p.val x *
      (if x k = i then (plurality x).val i / count x i else 0) =
    p.val i * ∑ x : Sample A n, mass p.val x *
        ((plurality (addVote i x)).val i / (1+(count x i:ℝ))) := by
  let F (a : A) (x : Sample A n) := if a = i then p.val i * (mass p.val x *
    ((plurality (addVote i x)).val i / (1+(count x i:ℝ)))) else 0
  calc
    _ = ∑ z : A × Sample A n, F z.1 z.2 := by
      symm
      refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => A) k) _ _ ?_
      rintro ⟨a,x⟩
      let y := k.insertNth (α:=fun _ => A) a x
      change F a x = mass p.val y * (if y k = i then (plurality y).val i / count y i else 0)
      have hk : y k = a := Fin.insertNth_apply_same ..
      rw [hk]
      by_cases he : a = i
      · have hm : mass p.val y = p.val a * mass p.val x := by
          rw [mass,← mul_prod_erase univ _ (mem_univ k),hk]
          exact congrArg (p.val a * ·) (erase_mass p.val k a x)
        unfold F
        rw [hm,if_pos he,if_pos he]
        unfold y
        simp [he,plurality,winners_insert,count_insert,mul_assoc]
      simp [F,he]
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm,mul_sum]
      simp [F]

theorem mark (p : Dist A) (i : A) :
    law (plurality (n:=n+1)) p.val i =
      (n+1:ℝ) * (p.val i * ∑ x : Sample A n, mass p.val x *
        ((plurality (addVote i x)).val i / (1+(count x i:ℝ)))) := by
  have ht := sum_congr (s₁:=univ) rfl fun (k : Fin (n+1)) _ => one_hit p i k
  rw [sum_comm] at ht
  simp only [← mul_sum,hit_count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at ht
  rw [mul_left_comm (n+1:ℝ)]
  exact ht

end Four
end Votes
#print axioms Votes.Four.mark
