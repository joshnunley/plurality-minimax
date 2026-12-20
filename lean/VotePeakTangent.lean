import VoteSelectionShortfall

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem peak_support [Nonempty A] (x : Sample A n) (t : ℝ) :
    2*t*((peak x:ℝ) - n*u A) ≤
      (∑ j, (err (uniform A) j x)^2) + t^2*(1-u A) := by
  obtain ⟨a,ha⟩ := has_winner x
  let f := fun j => err (uniform A) j x
  have hv : f a = (peak x:ℝ) - n*u A := by
    unfold f err
    rw [(mem_filter.mp ha).2]
    rfl
  have hs : ∑ j, f j = 0 := by
    simp only [f,err,sum_sub_distrib,←mul_sum,count_total,Dist.total,mul_one,sub_self]
  have hh (j : A) : 0 ≤ f j^2 + (2*t*u A)*f j + (t*u A)^2 +
      (if j=a then (-2*t*f a+t^2*(1-2*u A)) else 0) := by
    by_cases h : j = a
    · subst j
      rw [if_pos rfl]
      linarith only [sq_nonneg (f a - t*(1-u A))]
    rw [if_neg h]
    linarith only [sq_nonneg (f j + t*u A)]
  have h := sum_nonneg (s:=univ) fun j _ => hh j
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,hs,sum_const,
    card_univ,nsmul_eq_mul,sum_ite_eq',if_pos (mem_univ a),hv] at h
  change _ ≤ (∑ j, (f j)^2) + _
  have he : (Fintype.card A:ℝ) * u A = 1 := size_u A
  linarith only [h,congrArg (fun y : ℝ => y * (t^2*u A)) he]

theorem uniform_variance (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :
    avg (uniform A) (fun x : Sample A n => ∑ j, (err (uniform A) j x)^2) =
      (n:ℝ)*(1-u A) := by
  have hs : avg (uniform A) (fun x : Sample A n => ∑ j, (err (uniform A) j x)^2) =
      ∑ j, avg (uniform A) (fun x : Sample A n => (err (uniform A) j x)^2) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [hs]
  simp_rw [err_second]
  change ∑ _ : A, (n:ℝ)*(u A*(1-u A)) = _
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,←mul_assoc _ (u A),show
    (Fintype.card A:ℝ)*u A = 1 from size_u A,one_mul]

theorem tangent_slope (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) (t : ℝ) :
    2*t*slope A n ≤ ((n:ℝ)+t^2)*(1-u A) := by
  have h := avg_le (uniform A) (fun x : Sample A n => peak_support x t)
  rw [mul_avg,add_avg,uniform_variance,const_avg] at h
  have he : avg (uniform A) (fun x : Sample A n => (peak x:ℝ)-n*u A) = slope A n := by
    simp only [avg,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ (uniform A).total,one_mul]
    rfl
  rw [he] at h
  linarith only [h]

theorem cutoff_square (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 0 < n) (ht : n ≤ m^2) : 1 ≤ (m:ℝ)*cutoff A n := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h;subst m;simp at ht;omega)
  have he : (n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast ht
  rw [cutoff,←mul_div_assoc,le_div_iff₀ (slope_pos hn)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ)<m)
  linarith only [tangent_slope A n m,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (u_lt_one A).le)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.tangent_slope
#print axioms Votes.Phase.Sparse.cutoff_square

