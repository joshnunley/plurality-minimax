import VoteRunnerChain

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- Cross multiplication compares the upper tail with the unrestricted
total, including cases of zero mass. -/
theorem weighted_tail (n h : ℕ) (f g : ℕ → ℝ)
    (hfg : ∀ s t, s ≤ t → t ≤ n → f s * g t ≤ f t * g s) :
    (∑ t ∈ range (n+1), f t) * (∑ t ∈ range (n+1) with h < t, g t) ≤
    (∑ t ∈ range (n+1), g t) * (∑ t ∈ range (n+1) with h < t, f t) := by
  let U := (range (n+1)).filter fun t => h<t
  let L := (range (n+1)).filter fun t => ¬h<t
  have he (w : ℕ → ℝ) : ∑ t ∈ range (n+1), w t = (∑ t ∈ U, w t) + ∑ t ∈ L, w t :=
    (sum_filter_add_sum_filter_not (range (n+1)) (fun t => h<t) w).symm
  have hc : (∑ t ∈ L, f t)*(∑ t ∈ U, g t) ≤ (∑ t ∈ L, g t)*(∑ t ∈ U, f t) := by
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun s hs => ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨_,hs'⟩ := mem_filter.mp hs
    obtain ⟨ht',ht''⟩ := mem_filter.mp ht
    rw [mul_comm (g s)]
    exact hfg s t (by omega) (Nat.le_of_lt_succ (mem_range.mp ht'))
  rw [he f,he g,add_mul,add_mul]
  exact add_le_add (mul_comm _ _).le hc

def rivalMass (e : A) (n s : ℕ) :=
  (n.choose s:ℝ)*((↑(n-s):ℝ)*extraMass e s (n-s))

def rivalExcess (e : A) (n s : ℕ) :=
  (n.choose s:ℝ)*(size (others e)*extraPeak e s (n-s)) - rivalMass e n s

omit [Nontrivial A] in
theorem runner_tail (e : A) [Nonempty (others e)] (n h : ℕ) :
    (∑ t ∈ range (n+1), rivalExcess e n t) *
      (∑ t ∈ range (n+1) with h < t, rivalMass e n t) ≤
    (∑ t ∈ range (n+1), rivalMass e n t) *
      (∑ t ∈ range (n+1) with h < t, rivalExcess e n t) := by
  apply weighted_tail
  intro s t hst ht
  unfold rivalExcess rivalMass
  have hh := mul_le_mul_of_nonneg_left (runner_order e hst ht)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n.choose s))
      (Nat.cast_nonneg (α:=ℝ) (n.choose t))) (size_pos (others e)).le)
  linarith only [hh]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.weighted_tail
#print axioms Votes.Phase.Sparse.runner_tail

