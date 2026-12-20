import VoteWindow

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem peak_marked (ha : Leads p a) (hne : b ≠ a) (n : ℕ) :
    avg p (fun x : Sample A n => (peak (addVote a (addVote b x)):ℝ)) ≤
      1+(n:ℝ)*((n:ℝ)+3)/2*p.val a := by
  have hp := p.nn a
  by_cases h : n = 0
  · subst n
    apply le_trans (b:=1) _ (le_add_of_nonneg_right (by positivity))
    rw [←const_avg p 0 1]
    apply avg_le
    intro x
    have hc (v : A) : count x v = 0 := by simp [count]
    have he : peak (addVote a (addVote b x)) ≤ 1 := by
      apply Finset.sup_le_iff.mpr
      intro j _
      rw [count_add,count_add,hc]
      split_ifs <;> first | omega | exact (hne (by subst_vars;rfl)).elim
    exact_mod_cast he
  have hn : 0 < n := by omega
  have hh (x : Sample A n) :
      (peak (addVote a (addVote b x)):ℝ) ≤ (peak x:ℝ) + count x b + count x a := by
    have hv := peak_head (Nat.succ_pos _) (addVote b x) a
    rw [count_add,if_neg hne,zero_add] at hv
    exact_mod_cast hv.trans (Nat.add_le_add_right (peak_head hn x b) _)
  apply (avg_le p hh).trans
  rw [add_avg,add_avg]
  change Force.maxMean p n + Force.mean p (fun x : Sample A n => (count x b:ℝ)) +
    Force.mean p (fun x : Sample A n => (count x a:ℝ)) ≤ _
  rw [Force.mean_count,Force.mean_count]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb := mul_le_mul_of_nonneg_left (squares_le ha)
    (show 0 ≤ (n:ℝ)*((n:ℝ)-1)/2 by have := sub_nonneg.mpr hn';positivity)
  linarith only [peak_precise p hn,hb,mul_le_mul_of_nonneg_left (ha b)
    (Nat.cast_nonneg (α:=ℝ) n),hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp]

theorem pair_sharp (ha : Leads p a) (hn : 2 ≤ n)
    (b : A) :
    ((n:ℝ)-1)*(1 - 2/3*((n:ℝ)-1)^2*p.val a) * (p.val a*p.val b*(p.val a-p.val b)) ≤
      p.val a * pivot p n a b - p.val b * pivot p n b a := by
  by_cases h : b = a
  · simp [h]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2,by omega⟩
  let f : (A → ℕ) → ℝ := fun u => 2 - (univ.sup u:ℕ)
  have hc : 1 - 2/3*((m:ℝ)+1)^2*p.val a ≤ avg p (fun x : Sample A m => f (count (addVote a (addVote b x)))) := by
    have he : avg p (fun x : Sample A m => f (count (addVote a (addVote b x)))) =
        2 - avg p (fun x : Sample A m => (peak (addVote a (addVote b x)):ℝ)) := by
      simp only [avg,f,peak,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ p.total,one_mul]
    rw [he]
    have h₀ : (m:ℝ)*((m:ℝ)+3)/2 ≤ 2/3*((m:ℝ)+1)^2 := by
      nlinarith only [sq_nonneg ((m:ℝ)-1)]
    linarith only [peak_marked ha h m,mul_le_mul_of_nonneg_right h₀ (p.nn a)]
  have hx := flow_avg p h (ha b) (m+1+1)
  change (p.val a-p.val b)*avg p (fun x : Sample A (m+1+1) =>
    (count x a:ℝ)*((count x b:ℝ)*f (count x))) ≤ _ at hx
  rw [marked_pair p h f m] at hx
  apply le_of_mul_le_mul_left _ (show 0 < (↑(m+1+1):ℝ) by positivity)
  refine le_trans ?_ hx
  rw [show (↑(m+1+1):ℝ) = (m:ℝ)+2 by push_cast;ring]
  have hz : 0 ≤ (p.val a-p.val b)*(((m:ℝ)+2)*(m+1)*p.val a*p.val b) :=
    mul_nonneg (sub_nonneg.mpr (ha b)) (by have := p.nn a; have := p.nn b; positivity)
  linarith only [mul_le_mul_of_nonneg_left hc hz]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.pair_sharp

