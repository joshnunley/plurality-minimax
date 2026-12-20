import VotePrefixFace

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- The remaining input involves only integer parameters and empirical
counts. There is no share parameter and no varying probability measure. -/
def PrefixProblem (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (W : Finset A) (a b e : A), a ∈ W → b ∈ W → e ∈ W → a ≠ b → e ≠ a → e ≠ b →
    ∀ (l t : ℕ), n = l+t → 5 ≤ l → t^2 < l → Prefix W a b e n l t

theorem cutoff_from_prefix (hn : 9 ≤ n)
    (hc : 3 ≤ Fintype.card A → 9 ≤ n → PrefixProblem A n) : Conclusion A n := by
  apply cutoff_from_reduced (by omega)
  intro hm _ p a b hp s
  obtain ⟨l,t,he,hs,hb,hg⟩ := block hp s
  rw [hs,hb,hg,show (n:ℝ)-t = l by rw [he,Nat.cast_add,add_sub_cancel_right]]
  by_cases ht : l < t
  · rw [automatic p hp.1 ht,mul_zero,←hg]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cutoff_pos (by omega)).le) (gain_positive hp _)
  have hl : 5 ≤ l := by omega
  have hv : l ≤ n := by omega
  have hz : 0 < l := by omega
  by_cases hu : l ≤ t^2
  · exact forced_large hp hz hv (large_block A hz hv hu)
  obtain ⟨W,e,z,ha,hb',he',hae,hbe,h₀,h₁,hfit⟩ := fit_mask hp hm
  exact prefix_enough hfit h₀ h₁
    (hc hm (by omega) W a b e ha hb' he' hp.1 hae hbe l t he hl (lt_of_not_ge hu))

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.cutoff_from_prefix

