import VoteTransfer
import VoteShort
import Mathlib.Data.Fintype.Fin

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def addVote (a : A) (x : Sample A n) : Sample A (n+1) := Fin.cons a x

omit [Fintype A] in
theorem count_insert (k : Fin (n+1)) (a : A) (x : Sample A n) (j : A) :
    count (k.insertNth (α := fun _ => A) a x) j = (if a = j then 1 else 0) + count x j := by
  unfold count
  rw [card_filter, Fin.sum_univ_succAbove _ k, card_filter]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [Fintype A] in
theorem count_add (a : A) (x : Sample A n) (j : A) :
    count (addVote a x) j = (if a = j then 1 else 0) + count x j := by
  unfold count addVote
  rw [card_filter, Fin.sum_univ_succ, card_filter]
  simp only [Fin.cons_zero, Fin.cons_succ]

omit [Fintype A] [DecidableEq A] in
theorem erase_mass (p : A → ℝ) (k : Fin (n+1)) (a : A) (x : Sample A n) :
    (∏ l ∈ univ.erase k, p (k.insertNth (α := fun _ => A) a x l)) = mass p x := by
  rw [Fin.univ_succAbove n k, erase_cons, prod_map]
  simp only [Fin.coe_succAboveEmb, Fin.insertNth_apply_succAbove, mass]

theorem winners_insert (k : Fin (n+1)) (a : A) (x : Sample A n) :
    winners (k.insertNth (α := fun _ => A) a x) = winners (addVote a x) := by
  have hc : count (k.insertNth (α := fun _ => A) a x) = count (addVote a x) :=
    funext fun j => (count_insert k a x j).trans (count_add a x j).symm
  ext j
  have hmem (z : Sample A (n+1)) : j ∈ winners z ↔ count z j = peak z := by
    simp [winners]
  rw [hmem, hmem, peak, peak, hc]

variable [Nonempty A]

def added (p : Dist A) (n : ℕ) (a j : A) :=
  ∑ x : Sample A n, mass p.val x * (plurality (addVote a x)).val j

theorem marked (p : Dist A) (k : Fin (n+1)) (v : A → ℝ) (j : A) :
    ∑ x : Sample A (n+1), (∏ l ∈ univ.erase k, p.val (x l)) *
      v (x k) * (plurality x).val j = ∑ a, v a * added p n a j := by
  unfold added
  simp_rw [mul_sum]
  symm
  calc
    _ = ∑ z : A × Sample A n, v z.1 *
        (mass p.val z.2 * (plurality (addVote z.1 z.2)).val j) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => A) k) _ _ fun z => ?_
      change _ = (∏ l ∈ univ.erase k, p.val (k.insertNth (α := fun _ => A) z.1 z.2 l)) *
        v (k.insertNth (α := fun _ => A) z.1 z.2 k) * (plurality (k.insertNth (α := fun _ => A) z.1 z.2)).val j
      rw [erase_mass, Fin.insertNth_apply_same]
      simp only [plurality, winners_insert]
      ring

theorem derivative_added (p : Dist A) (v : A → ℝ) (j : A) :
    change (plurality (n := n+1)) p v j = (n+1 : ℝ) * ∑ a, v a * added p n a j := by
  unfold change
  simp_rw [sum_mul]
  rw [sum_comm]
  simp only [marked, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]

theorem derivative_move (p : Dist A) (a b j : A) :
    change (plurality (n := n+1)) p (move a b) j =
      (n+1 : ℝ) * (added p n a j - added p n b j) := by
  rw [derivative_added]
  simp [move, sub_mul, sum_sub_distrib, pure, ite_mul]

end Votes

#print axioms Votes.derivative_move
