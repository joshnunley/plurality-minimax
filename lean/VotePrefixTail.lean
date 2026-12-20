import VotePrefixEnd

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem high_count (x : Sample A l) (hne : e ≠ b) (he : l < 2*count x e) :
    count x b < count x e := by
  have ht := count_total x
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({e,b}:Finset A))
    (f:=fun i => (count x i:ℝ)) (fun i _ _ => Nat.cast_nonneg _)
  rw [ht,sum_insert (by simp [hne]),sum_singleton] at h
  have h₁ : count x e + count x b ≤ l := by exact_mod_cast h
  omega

theorem charge_negative (x : Sample A l) (hab : a ≠ b) (hne : e ≠ b)
    (he : l < 2*count x e) (j : A) (n t : ℕ) :
    chargeWord a b n t x j ≤ 0 := by
  have hh : b ∉ best (addCount a t (count x)) := by
    intro h
    have hi := (survives hab h).2.1
    exact (high_count x hne he).not_ge ((count_le x e).trans_eq (mem_filter.mp hi).2.symm)
  have hx : boosted a t x b = 0 := elect_zero _ hh
  have hz : boosted a t x a ≤ 1 := (single_le_sum
    (f:=boosted a t x) (fun i _ => boost_nn a t x i) (mem_univ a)).trans_eq (boost_total a t x)
  rw [chargeWord,hx,mul_zero,mul_zero,add_zero,zero_sub,neg_nonpos]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Dist.nn _ _)) (sub_nonneg.mpr hz)

def PrefixEntry (W : Finset A) (a b e : A) (n l t h : ℕ) :=
  0 ≤ ∑ z : Sample A l × A,
      if count z.1 e + bonusIndex e z.2 ≤ h then
        mass (mask W) z.1 * mask W z.2 * chargeWord a b n t z.1 z.2 else 0

theorem high_prefix {W : Finset A} (hab : a ≠ b) (hne : e ≠ b)
    (ht : 0 ≤ ∑ z : Sample A l × A, mass (mask W) z.1 * mask W z.2 *
      chargeWord a b n t z.1 z.2) {h : ℕ} (he : l < 2*h) :
    PrefixEntry W a b e n l t h := by
  refine ht.trans (sum_le_sum fun z _ => ?_)
  split
  next => exact le_rfl
  next h₁ =>
    have hm (i : A) : 0 ≤ mask W i := by unfold mask;split <;> norm_num
    have hh : bonusIndex e z.2 ≤ 1 := by unfold bonusIndex;split <;> omega
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (prod_nonneg (fun _ _ => hm _)) (hm _))
      (charge_negative z.1 hab hne (by omega) _ _ _)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.charge_negative
#print axioms Votes.Phase.Sparse.high_prefix

