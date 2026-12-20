import VoteSparseFirst

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem swap_linear (p : Dist A) (j k : A) (f : A → ℝ) :
    (∑ v, p.val v * f v) - (∑ v, (pull p (Equiv.swap j k)).val v * f v) =
      (p.val j-p.val k)*(f j-f k) := by
  rw [←sum_sub_distrib]
  by_cases h : j = k
  · simp [pull,h]
  rw [←sum_erase_add _ _ (mem_univ j),
    ←sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm h,mem_univ k⟩)]
  have hz : ∑ v ∈ (univ.erase j).erase k,
      (p.val v * f v - (pull p (Equiv.swap j k)).val v * f v) = 0 := by
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨hk,hv⟩ := mem_erase.mp hv
    simp [pull,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hv).1 hk]
  rw [hz]
  simp only [pull,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

omit [Nontrivial A] in
theorem swap_avg (p : Dist A) (j k : A) (f : Sample A (n+1) → ℝ) :
    let q := pull p (Equiv.swap j k)
    let H := fun v (x : Sample A n) => f (addVote v x)
    avg p f - avg q f =
      (p.val j-p.val k)*(avg p (H j)-avg p (H k)) +
      ∑ v, q.val v * (avg p (H v)-avg q (H v)) := by
  intro q H
  rw [avg_head,avg_head q,←swap_linear p j k (fun v => avg p (H v))]
  simp only [mul_sub (q.val _),sum_sub_distrib,q,H]
  ring

omit [Nontrivial A] in
theorem count_envelope (p : Dist A) (hij : i ≠ j) (hik : i ≠ k)
    (n : ℕ) (g : ℕ → ℝ) :
    ∑ v, (pull p (Equiv.swap j k)).val v *
      avg p (fun x : Sample A n => g (count (addVote v x) i)) =
      avg p (fun x : Sample A (n+1) => g (count x i)) := by
  symm
  rw [avg_head,←sub_eq_zero] 
  rw [swap_linear]
  simp only [count_add,if_neg hij.symm,if_neg hik.symm,sub_self,mul_zero]

omit [DecidableEq A] [Nontrivial A] in
theorem abs_avg (p : Dist A) (f g : Sample A n → ℝ) (h : ∀ x, |f x| ≤ g x) :
    |avg p f| ≤ avg p g := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (mass_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h _) (mass_nn _ _)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.swap_avg
#print axioms Votes.Phase.Sparse.count_envelope

