import VoteSparseSwap

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem two_heads (p : Dist A) (hij : i ≠ j) (hik : i ≠ k)
    (f : Sample A (n+1) → ℝ) (g : ℕ → ℝ)
    (h : ∀ x, |f x| ≤ g (count x i)) :
    |avg p (fun x => f (addVote j x)) - avg p (fun x => f (addVote k x))| ≤
      2 * avg p (fun x : Sample A n => g (count x i)) := by
  have hu (v : A) (hv : i ≠ v) : |avg p (fun x => f (addVote v x))| ≤
      avg p (fun x : Sample A n => g (count x i)) := by
    apply abs_avg
    intro x
    simpa only [count_add,if_neg hv.symm,zero_add] using h (addVote v x)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hu j hij) (hu k hik))

omit [Nontrivial A] in
theorem variation {n : ℕ} (p : Dist A) (hij : i ≠ j) (hik : i ≠ k)
    (hp : p.val k ≤ p.val j) (f : Sample A (n+1) → ℝ) (g : ℕ → ℝ)
    (h : ∀ x, |f x| ≤ g (count x i)) :
    |avg p f - avg (pull p (Equiv.swap j k)) f| ≤
      2*((n:ℝ)+1)*(p.val j-p.val k) * avg p (fun x : Sample A n => g (count x i)) := by
  let q := pull p (Equiv.swap j k)
  let H := fun v (x : Sample A n) => f (addVote v x)
  let G := avg p (fun x : Sample A n => g (count x i))
  have hx : |∑ v, q.val v * (avg p (H v)-avg q (H v))| ≤
      2*(n:ℝ)*(p.val j-p.val k) * G := by
    cases n with
    | zero => simp [avg,mass]
    | succ n =>
      have hi (v : A) : |q.val v * (avg p (H v)-avg q (H v))| ≤
          2*(↑(n+1):ℝ)*(p.val j-p.val k) *
          (q.val v * avg p (fun x : Sample A n => g (count (addVote v x) i))) := by
        rw [abs_mul,abs_of_nonneg (q.nn v),mul_left_comm _ (q.val v),Nat.cast_succ]
        apply mul_le_mul_of_nonneg_left _ (q.nn v)
        simp only [count_add]
        exact variation p hij hik hp (H v) (fun y => g ((if v=i then 1 else 0)+y))
          (fun x => by simpa only [H,count_add] using h (addVote v x))
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (s:=univ) (fun v _ => hi v)).trans_eq
      rw [←mul_sum,count_envelope p hij hik n g]
  rw [swap_avg p j k f]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (two_heads p hij hik f g h) (sub_nonneg.mpr hp)) hx).trans_eq
  unfold G
  ring
termination_by n

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.variation

