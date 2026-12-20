import VoteTieReduce

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- Net tie comparison per word, with the share of the regular
names measured by the number of their ballots. -/
def tieWord (a b e : A) (x : Sample A n) :=
  n * (size A - 1) * cutoff A n *
    (((count x b:ℝ)-count x a) * (plurality x).val b) - (n - (count x e:ℝ))

omit [Nontrivial A] in
theorem regular_total (hp : ∀ j, j ≠ e → p.val j = p.val b) :
    (size A - 1) * p.val b = 1 - p.val e := by
  have h := sum_erase_add univ p.val (mem_univ e)
  rw [sum_congr (s₂:=univ.erase e) rfl
    (fun i hi => hp i (mem_erase.mp hi).1),p.total,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ e),card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨e⟩),
    Nat.cast_one] at h
  exact eq_sub_of_add_eq h

theorem tie_average (hp : ∀ j, j ≠ e → p.val j = p.val b) (a : A) (n : ℕ) :
    mean p (fun x : Sample A n => tieWord a b e x) =
    n * (size A - 1) * (cutoff A n * Force.score p a b n 0 - p.val b) := by
  have hc := Poll.count_mean p e n
  unfold Poll.avg at hc
  simp only [mean,tieWord,mul_sub (mass p.val _),sum_sub_distrib,←sum_mul,
    sum_mass _ p.total,one_mul,hc,Force.score,boosted_zero]
  rw [show (n:ℝ)-n*p.val e = n*((size A-1)*p.val b) by rw [regular_total hp];ring]
  rw [←mul_assoc,mul_sub ((n:ℝ)*(size A-1))]
  congr 1
  rw [←mul_assoc,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.tie_average

