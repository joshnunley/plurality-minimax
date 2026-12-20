import VoteRunnerFinish

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [DecidableEq A] [Nontrivial A] in
theorem disjoint_covariance (p : Dist A) (f g : A → ℝ)
    (hf : ∀ i, f i ≤ x) (hg : ∀ i, g i ≤ y) (he : ∀ i, f i = x ∨ g i = y) :
    (∑ i, p.val i * (f i * g i)) ≤ (∑ i, p.val i * f i) * ∑ i, p.val i * g i := by
  have hh (i : A) : p.val i * (f i * g i) =
      (p.val i * f i)*y + (p.val i * g i)*x - p.val i * (x*y) := by
    rcases he i with h|h <;> rw [h] <;> ring
  rw [sum_congr rfl (fun i _ => hh i),sum_sub_distrib,sum_add_distrib,
    ←sum_mul,←sum_mul,←sum_mul,p.total,one_mul]
  linarith only [mul_nonneg (sub_nonneg.mpr (weighted p x hf)) (sub_nonneg.mpr (weighted p y hg))]

omit [Nontrivial A] in
theorem count_covariance (p : Dist A) (e : A) (n : ℕ)
    (f : (A → ℕ) → ℝ) (g : ℕ → ℝ) (hf : Antitone f) (hg : Antitone g)
    (he : ∀ c, f (addCount e 1 c) = f c) :
    avg p (fun x : Sample A n => f (count x) * g (count x e)) ≤
      avg p (fun x : Sample A n => f (count x)) * avg p (fun x : Sample A n => g (count x e)) := by
  induction n generalizing f g with
  | zero =>
    have h (x : Sample A 0) : count x = fun _ => 0 := by funext i; simp [count]
    simp only [h,const_avg,le_refl]
  | succ n ih =>
    let F := fun j c => f (addCount j 1 c)
    let G := fun j (s : ℕ) => g ((if j=e then 1 else 0)+s)
    have h₀ (j : A) : Antitone (F j) := by
      intro u v h
      exact hf (fun i => Nat.add_le_add_left (h i) _)
    have h₁ (j : A) : Antitone (G j) := fun _ _ h => hg (Nat.add_le_add_left h _)
    have h₂ (j : A) (c : A → ℕ) : F j (addCount e 1 c) = F j c := by
      have h : addCount j 1 (addCount e 1 c) = addCount e 1 (addCount j 1 c) := by
        funext i; simp only [addCount];omega
      exact (congrArg f h).trans (he _)
    have hw (j : A) (x : Sample A n) : count (addVote j x) = addCount j 1 (count x) :=
      funext (count_add j x)
    rw [avg_head,avg_head (n:=n) p (fun x => f (count x)),
      avg_head (n:=n) p (fun x => g (count x e))]
    simp_rw [hw]
    apply le_trans (sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left
      (ih (F j) (G j) (h₀ j) (h₁ j) (h₂ j)) (p.nn j))
    apply disjoint_covariance p _ _ (x:=avg p (fun x : Sample A n => f (count x)))
      (y:=avg p (fun x : Sample A n => g (count x e)))
    · exact fun _ => avg_le _ fun x => hf (fun i => Nat.le_add_left _ _)
    · exact fun _ => avg_le _ fun x => hg (Nat.le_add_left _ _)
    intro j
    by_cases h : j=e
    · left;subst j;simp only [F,he]
    right
    simp only [G,if_neg h,zero_add]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.disjoint_covariance
#print axioms Votes.Phase.Sparse.count_covariance

