import VoteCapFinish

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem generating_count (p : Dist A) (e : A) (n : ℕ) (r : ℝ) :
    avg p (fun x : Sample A n => r ^ count x e) = (1 + (r-1)*p.val e)^n := by
  induction n with
  | zero =>
    have h (x : Sample A 0) : count x e = 0 := by simp [count]
    simp only [h,pow_zero,const_avg]
  | succ n ih =>
    rw [avg_head]
    have he (j : A) (x : Sample A n) :
        r ^ count (addVote j x) e = (1+(if j=e then r-1 else 0))*r ^ count x e := by
      rw [count_add,pow_add]
      split <;> ring
    simp_rw [he,mul_avg,ih,←mul_assoc (p.val _)]
    rw [←sum_mul,pow_succ,mul_comm _ (1 + (r-1)*p.val e)]
    congr 1
    simp only [mul_add,mul_one,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
      mem_univ,if_true,p.total]
    ring

theorem atom_moment (e : A) (l h : ℕ) (hr : 1 ≤ r) :
    r^h * countAtom e l h ≤ (1 + (r-1)*u A)^l := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  rw [show u A = (uniform A).val e from rfl,←generating_count]
  change r^h * avg (uniform A) (fun x : Sample A l =>
    if count x e = h then 1 else 0) ≤ _
  rw [←mul_avg]
  apply avg_le
  intro x
  by_cases hx : count x e=h
  · simp [hx]
  simp only [if_neg hx,mul_zero]
  exact pow_nonneg hr₀ _

theorem three_moment (e : A) (hm : 32 ≤ Fintype.card A) (l h : ℕ) :
    3^h * countAtom e l h ≤ (17/16)^l := by
  have hu : u A ≤ 1/32 := by
    rw [u,one_div]
    exact inv_anti₀ (by norm_num) (by unfold size;exact_mod_cast hm)
  exact (atom_moment e l h (by norm_num : (1:ℝ) ≤ 3)).trans
    (pow_le_pow_left₀ (by linarith [u_pos A]) (by linarith) _)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.generating_count
#print axioms Votes.Phase.Sparse.atom_moment
#print axioms Votes.Phase.Sparse.three_moment

