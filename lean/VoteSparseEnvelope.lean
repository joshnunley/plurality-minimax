import VoteSparseWins

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

def envelope (n : ℕ) (r : ℝ) (l : ℕ) : ℝ :=
  n * r + ((l:ℝ) + n * ((l:ℝ)*(l-1:ℝ)))

theorem ticket (hn : 0 < n) (x : Sample A n) (a : A) :
    n * (plurality x).val a ≤
    (count x a:ℝ) + n * ((count x a:ℝ)*(count x a-1:ℝ)) := by
  rcases (show count x a = 0 ∨ count x a = 1 ∨ 2 ≤ count x a by omega) with h|h|h
  · have hw : a ∉ winners x := by
      intro hi
      have hm := (mem_filter.mp hi).2
      have hp := positive_peak hn x
      omega
    simp [h,loser_zero hw]
  · rcases (Dist.nn (plurality x) a).eq_or_lt with hz|hz
    · simp [←hz,h]
    have hu := (plurality_top _ _ hz.ne').symm.trans h
    rw [tied_win hu h,h]
    simp [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)]
  have hl : (2:ℝ) ≤ count x a := by exact_mod_cast h
  have hm : 1 ≤ (count x a:ℝ)*((count x a:ℝ)-1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left ((dist_le_one _ _).trans hm) (Nat.cast_nonneg _)

omit [Nontrivial A] in
theorem count_pair (p : Dist A) (a : A) (n : ℕ) :
    avg p (fun x : Sample A n => (count x a:ℝ)*((count x a:ℝ)-1)) =
    (n:ℝ)*((n:ℝ)-1)*p.val a^2 := by
  have he (x : Sample A n) : (count x a:ℝ)*((count x a:ℝ)-1) =
      (err p a x)^2 + (2*n*p.val a-1)*err p a x + ((n*p.val a)^2-n*p.val a) := by
    unfold err
    ring
  simp_rw [he]
  rw [add_avg,add_avg,mul_avg,const_avg,err_second,mean_zero]
  ring

omit [Nontrivial A] in
theorem expected_ticket (p : Dist A) (a : A) (hm : m ≤ n) :
    avg p (fun x : Sample A m => envelope n (p.val a) (count x a)) ≤
    n * (2*p.val a + (n:ℝ)^2*p.val a^2) := by
  have hc : avg p (fun x : Sample A m => (count x a:ℝ)) = m * p.val a := Force.mean_count _ _ _
  simp only [envelope,add_avg,const_avg,hc,mul_avg,count_pair]
  have h : (m:ℝ) ≤ n := Nat.cast_le.mpr hm
  have hp := p.nn a
  have hh : (m:ℝ)*(m-1:ℝ) ≤ (n:ℝ)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith only [mul_le_mul_of_nonneg_right h hp,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg (p.val a)))
      (Nat.cast_nonneg (α:=ℝ) n)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.ticket
#print axioms Votes.Phase.Sparse.expected_ticket

