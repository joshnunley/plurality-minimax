import VoteRelative

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] [DecidableEq A] in
theorem benchmark_share [Nonempty A] {R : Rule A n} (hd : 0 < d)
    (hb : Bounds R d (bench A d)) (i : A) :
    law R (uniform A).val i = u A := by
  have hh (j : A) : u A ≤ law R (uniform A).val j := by
    have h := hb (uniform A) j
    rw [uniform_risk,bench,mul_le_mul_iff_right₀ hd] at h
    linarith only [h]
  refine (hh i).antisymm' ?_
  by_contra! hl
  have hsum : (∑ _j : A, u A) < ∑ j, law R (uniform A).val j :=
    sum_lt_sum (fun j _ => hh j) ⟨i,mem_univ _,hl⟩
  rw [sum_const,card_univ,nsmul_eq_mul,sum_law R _ (uniform A).total] at hsum
  exact hsum.ne (size_u A)

/- Full directional derivative of an arbitrary rule meeting the benchmark.
The sample ordering and the tie treatment are unrestricted. -/
omit [Nontrivial A] [DecidableEq A] in
theorem benchmark_response [Nonempty A] {R : Rule A n} (hd : 0 < d)
    (hb : Bounds R d (bench A d)) (v : A → ℝ) (hv : ∑ i, v i = 0) (i : A) :
    change R (uniform A) v i = v i/d := by
  have ht : Tangent (uniform A) v :=
    ⟨hv,fun _ h => ((u_pos A).ne' h).elim⟩
  have hw : Worst R d (uniform A) i := by
    intro q j
    rw [uniform_risk,benchmark_share hd hb]
    exact hb q j
  have h := stationary_base hw ht i
  have hval (j : A) : (uniform A).val j - (uniform A).val i = 0 := sub_self _
  simp only [benchmark_share hd hb,←sum_mul,hv,zero_mul,sub_zero,hval,sum_const_zero] at h
  rw [eq_div_iff hd.ne']
  linarith only [h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.benchmark_share
#print axioms Votes.Phase.Sparse.benchmark_response

