import VoteCovCut

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def dropOne (k : Fin (n+1)) (x : Sample A (n+1)) : Sample A n := x ∘ k.succAbove

omit [DecidableEq A] [Fintype A] [Nontrivial A] in
theorem drop_insert (k : Fin (n+1)) (a : A) (x : Sample A n) :
    dropOne k (k.insertNth (α:=fun _ => A) a x) = x := by
  funext i
  simp [dropOne]

omit [DecidableEq A] [Nontrivial A] in
theorem mean_drop (p : Dist A) (k : Fin (n+1)) (f : Sample A n → ℝ) :
    mean p (fun x => f (dropOne k x)) = mean p f := by
  unfold mean
  symm
  calc
    _ = ∑ z : A × Sample A n, p.val z.1 * (mass p.val z.2 * f z.2) := by
      rw [Fintype.sum_prod_type]
      simp only [←mul_sum,←sum_mul,p.total,one_mul]
    _ = _ := by
      refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => A) k) _ _ fun z => ?_
      change _ = mass p.val (k.insertNth (α:=fun _ => A) z.1 z.2) *
        f (dropOne k (k.insertNth (α:=fun _ => A) z.1 z.2))
      conv_rhs => rw [drop_insert,mass,←mul_prod_erase _ _ (mem_univ k),erase_mass,Fin.insertNth_apply_same,
        mul_assoc]

omit [Nontrivial A] [Fintype A] in
theorem drop_count (k : Fin (n+1)) (x : Sample A (n+1)) (j : A) :
    count x j = (if x k = j then 1 else 0) + count (dropOne k x) j := by
  rw [count,card_filter,Fin.sum_univ_succAbove _ k,count,card_filter]
  rfl

omit [Nontrivial A] in
theorem drop_lower (x : Sample A (n+1)) [Nonempty A] :
    (n:ℝ) * peak x ≤ ∑ k : Fin (n+1), (peak (dropOne k x):ℝ) := by
  obtain ⟨j,hj⟩ := has_winner x
  have hm := (mem_filter.mp hj).2
  have he (k : Fin (n+1)) :
      (peak x:ℝ) - (if x k = j then 1 else 0) = count (dropOne k x) j := by
    rw [←hm,drop_count k x,Nat.cast_add,apply_ite Nat.cast]
    simp
  calc
    _ = ∑ k : Fin (n+1), ((peak x:ℝ) - (if x k = j then 1 else 0)) := by
      rw [sum_sub_distrib,←cast_count,hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_succ]
      ring
    _ ≤ _ := sum_le_sum fun k _ => (he k).trans_le (Nat.cast_le.mpr (count_le _ _))

theorem max_subsample (p : Dist A) (n : ℕ) :
    (n:ℝ)*maxMean p (n+1) ≤ ((n:ℝ)+1)*maxMean p n := by
  calc
    _ ≤ ∑ x : Sample A (n+1), mass p.val x *
        ∑ k, (peak (dropOne k x):ℝ) := by
      rw [maxMean,mean,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (drop_lower x) (mass_nn p x)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      have h (k : Fin (n+1)) :
          ∑ x, mass p.val x * (peak (dropOne k x):ℝ) = maxMean p n :=
        mean_drop p k (fun x => (peak x:ℝ))
      simp_rw [h]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.max_subsample

