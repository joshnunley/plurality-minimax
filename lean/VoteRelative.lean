import VoteCreditMark

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force

omit [Nontrivial A] in
theorem marked_credit (p : Dist A) {u : A → ℕ} (hj : u j = 0) (n : ℕ) :
    chances p u (n+1) j =
      ((n:ℝ)+1)*(p.val j * avg p (fun x : Sample A n => credit (votesWith u x) j)) := by
  let f (v : A → ℕ) := election (fun i => u i + v i) j / (v j:ℝ)
  have he (x : Sample A (n+1)) :
      election (votesWith u x) j = (count x j:ℝ) * f (count x) := by
    by_cases h : count x j = 0
    · rw [elect_zero _ (every_winner hj h),h,Nat.cast_zero,zero_mul]
    change election (votesWith u x) j = _ * (election (votesWith u x) j / (count x j:ℝ))
    exact (mul_div_cancel₀ (election (votesWith u x) j) (Nat.cast_ne_zero.mpr h : (count x j:ℝ) ≠ 0)).symm
  have hx (x : Sample A n) : f (count (addVote j x)) = credit (votesWith u x) j := by
    have hd : (fun i => u i + count (addVote j x) i) = addCount j 1 (votesWith u x) := by
      funext i
      rw [count_add,addCount,votesWith,add_left_comm]
    unfold f
    unfold credit
    rw [hd]
    congr 1
    simp [count_add,votesWith,hj,add_comm]
  unfold chances
  calc
    _ = avg p (fun x : Sample A (n+1) => (count x j:ℝ) * f (count x)) :=
      congrArg (avg p) (funext he)
    _ = _ := by
      rw [marked_mean p j f n]
      exact congrArg (fun g : Sample A n → ℝ => ((n:ℝ)+1)*(p.val j * avg p g)) (funext hx)

omit [Nontrivial A] in
theorem relative (p : Dist A) {u : A → ℕ} (hj : u j = 0) (hk : u k = 0)
    (hp : p.val k ≤ p.val j) (hn : 0 < n) :
    p.val j * chances p u n k ≤ p.val k * chances p u n j := by
  cases n with
  | zero => omega
  | succ n =>
    let π := Equiv.swap j k
    have h (x : Sample A n) (i : A) :
        votesWith u (label π x) (π i) = votesWith u x i := by
      rw [votesWith,votesWith,count_label]
      by_cases hi : i = j
      · subst i; simp [π,hj,hk]
      by_cases hi' : i = k
      · subst i; simp [π,hj,hk]
      rw [show π i = i from Equiv.swap_apply_of_ne_of_ne hi hi']
    have hh : avg p (fun x : Sample A n => credit (votesWith u x) k) ≤
        avg p (fun x : Sample A n => credit (votesWith u x) j) := by
      rw [avg,avg,←sub_nonneg,←sum_sub_distrib]
      simp_rw [←mul_sub]
      apply pair_comparison p hp
      · intro x
        have hj' := credit_swap _ _ π (h x) j
        have hk' := credit_swap _ _ π (h x) k
        simp only [π,Equiv.swap_apply_left,Equiv.swap_apply_right] at hj' hk'
        rw [hj',hk',neg_sub]
      intro x hx
      exact sub_nonneg.mpr (credit_mono _ (by simpa only [votesWith,hj,hk,zero_add] using hx))
    rw [marked_credit p hj,marked_credit p hk]
    have hz : 0 ≤ ((n:ℝ)+1)*p.val j*p.val k := by have := p.nn j;have := p.nn k;positivity
    linarith only [mul_le_mul_of_nonneg_left hh hz]

theorem relative_law (p : Dist A) (hp : p.val k ≤ p.val j) (hn : 0 < n) :
    p.val j * law (P A n) p.val k ≤ p.val k * law (P A n) p.val j := by
  have h := relative p (u:=fun _ => 0) (j:=j) (k:=k) rfl rfl hp hn
  have hv (x : Sample A n) : votesWith (fun _ => 0) x = count x := funext fun i => zero_add _
  simp only [chances,hv] at h
  exact h

omit [Nontrivial A] in
theorem relative_forced (p : Dist A) (haj : a ≠ j) (hak : a ≠ k)
    (hp : p.val k ≤ p.val j) (hn : 0 < n) (t : ℕ) :
    p.val j * chance p a n t k ≤ p.val k * chance p a n t j :=
  relative p (u:=fun i => if a=i then t else 0) (if_neg haj) (if_neg hak) hp hn

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.relative_law
#print axioms Votes.Phase.Sparse.relative_forced

