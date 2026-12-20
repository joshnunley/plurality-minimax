import VoteSparseOwn

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem reward_swap (p : Dist A) (haj : a ≠ j) (hak : a ≠ k) (d : ℝ) (x : Sample A n) :
    reward p a j k d (label (Equiv.swap j k) x) = reward p a j k d x := by
  have hw (i : A) : worth p j k (Equiv.swap j k i) = worth p j k i := by
    by_cases hi : i=j
    · subst i; simp [worth]
    by_cases hk : i=k
    · subst i; simp [worth,hi]
    simp only [Equiv.swap_apply_of_ne_of_ne hi hk]
  have ha := plurality_label (Equiv.swap j k) x a
  rw [Equiv.swap_apply_of_ne_of_ne haj hak] at ha
  rw [reward,reward,ha]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.swap j k) _ _ fun i => ?_
  rw [hw,plurality_label]

def impact (p : Dist A) (a j k : A) (d : ℝ) (x : Sample A n) :=
  ((n:ℝ)+1) * (reward p a j k d (addVote j x) - reward p a j k d (addVote k x))

theorem impact_odd (p : Dist A) (haj : a ≠ j) (hak : a ≠ k) (d : ℝ) (x : Sample A n) :
    impact p a j k d (label (Equiv.swap j k) x) = -impact p a j k d x := by
  have he (v : A) : reward p a j k d (addVote (Equiv.swap j k v) (label (Equiv.swap j k) x)) =
      reward p a j k d (addVote v x) := by rw [←label_add,reward_swap p haj hak]
  have hj := he j
  have hk := he k
  rw [Equiv.swap_apply_left] at hj
  rw [Equiv.swap_apply_right] at hk
  rw [impact,impact,hj,hk]
  ring

theorem impact_bound (ha : Leads p a) (haj : a ≠ j) (hak : a ≠ k)
    (hd : 0 ≤ d) (hu : d ≤ 1) (x : Sample A n) :
    |impact p a j k d x| ≤ envelope (n+1) (p.val a) (count x a) := by
  have h₁ := reward_limit ha hd hu (Nat.succ_pos n) (addVote j x) j k
  have h₂ := reward_limit ha hd hu (Nat.succ_pos n) (addVote k x) j k
  rw [count_add,if_neg haj.symm,zero_add,Nat.cast_succ] at h₁
  rw [count_add,if_neg hak.symm,zero_add,Nat.cast_succ] at h₂
  rw [impact,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem impact_avg (ha : Leads p a) (haj : a ≠ j) (hak : a ≠ k)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hp : p.val k ≤ p.val j) (n : ℕ) :
    -((n:ℝ)+1) * (p.val j-p.val k) *
      (((n:ℝ)+2) * (2*p.val a + ((n:ℝ)+2)^2*p.val a^2)) ≤
    avg p (impact (n:=n+1) p a j k d) := by
  let f := impact (n:=n+1) p a j k d
  have he : avg (pull p (Equiv.swap j k)) f = -avg p f := by
    rw [avg,avg,←sum_neg_distrib]
    exact Fintype.sum_equiv (label (Equiv.swap j k)) _ _ fun x => by
      rw [mass_label,show f (label (Equiv.swap j k) x) = -f x from impact_odd _ haj hak d x,
        mul_neg,neg_neg]
  have h := variation p haj hak hp f (envelope (n+1+1) (p.val a))
    (impact_bound ha haj hak hd hu)
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left (expected_ticket p a (show n ≤ n+1+1 by omega))
    (show 0 ≤ 2*((n:ℝ)+1)*(p.val j-p.val k) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hp))
  have h₀ := (neg_le_abs _).trans (h.trans hh)
  rw [show (↑(n+1+1):ℝ) = (n:ℝ)+2 by push_cast;ring] at h₀
  unfold f at h₀
  linarith only [h₀]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.impact_avg

