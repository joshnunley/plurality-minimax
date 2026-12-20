import VoteWideRange

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem slope_rises (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    slope A n ≤ slope A (n+1) := by
  have hx (x : Sample A n) :
      (peak x:ℝ) + u A ≤
        ∑ v, (uniform A).val v * (peak (addVote v x):ℝ) := by
    obtain ⟨j,hj⟩ := has_winner x
    have hm := (mem_filter.mp hj).2
    have h (v : A) : (peak x:ℝ)+(if v=j then 1 else 0) ≤ (peak (addVote v x):ℝ) := by
      have h₁ := count_le (addVote v x) j
      rw [count_add,hm,add_comm] at h₁
      split_ifs at * <;> exact_mod_cast h₁
    apply le_trans _ (sum_le_sum (s:=univ)
      (fun v _ => mul_le_mul_of_nonneg_left (h v) ((uniform A).nn v)))
    simp only [mul_add,sum_add_distrib,←sum_mul,Dist.total,one_mul,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,if_true]
    exact le_rfl
  have hl := avg_le (uniform A) hx
  unfold addVote at hl
  rw [add_avg,const_avg,←avg_cons (uniform A) (fun x : Sample A (n+1) => (peak x:ℝ))] at hl
  change avg (uniform A) (fun x : Sample A n => (peak x:ℝ)) - n*u A ≤
    avg (uniform A) (fun x : Sample A (n+1) => (peak x:ℝ)) - (↑(n+1):ℝ)*u A
  rw [Nat.cast_succ]
  linarith only [hl]

theorem cutoff_falls (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hm : 0 < m) (h : m ≤ n) : cutoff A n ≤ cutoff A m := by
  have hs : slope A m ≤ slope A n := by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (slope_rises A _)
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (u_lt_one A).le) (slope_pos hm) hs

theorem high_cutoff (hn : 9 ≤ n) (hd : 24/25 ≤ cutoff A n) : Conclusion A n := by
  have hu := hd.trans (cutoff_falls A (by decide : 0 < 3) (by omega))
  rw [Rival.cut3,le_div_iff₀ (add_pos zero_lt_one (u_pos A))] at hu
  apply conclusion (by omega)
  intro p a _ he ha
  apply small_max ha.leads (by omega) hd he
  linarith only [lead_small (by omega) ha.leads (cutoff_pos (by omega)).le he,hu,hd]

/-- Both regimes for every number of ballots in fields at least
thirteen times the square of the sample size. -/
theorem quadratic (hn : 9 ≤ n) (hm : 13*n^2 ≤ Fintype.card A) : Conclusion A n :=
  high_cutoff (by omega) (wide_price A (by omega) hm).1

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.cutoff_falls
#print axioms Votes.Phase.Sparse.high_cutoff
#print axioms Votes.Phase.Sparse.quadratic

