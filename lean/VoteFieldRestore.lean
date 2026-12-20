import VoteFieldSlice

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


/-- Total excess number of leaders seen when the ballots for the
erased name are replaced with fresh uniform ballots. -/
def restoration (e : A) [Nonempty (others e)] (n : ℕ) :=
  size (others e) * ∑ s ∈ range (n+1),
    countAtom e n s * (slope (others e) n - slope (others e) (n-s))

theorem restoration_identity (e : A) [Nonempty (others e)] (n : ℕ) :
    restoration e n = size (others e) * (slope (others e) n - slope A n)
        + (1 - u A) * gapMean A n := by
  have hu : size (others e) * u A = 1 - u A := by
    rw [size_others,sub_mul,size_u,one_mul]
  unfold restoration
  simp_rw [mul_sub (countAtom e n _)]
  rw [sum_sub_distrib,←sum_mul,countAtom_sum,one_mul,field_slices,←hu]
  ring

theorem restoration_nn (e : A) [Nontrivial (others e)] (n : ℕ) :
    0 ≤ restoration e n := by
  apply mul_nonneg (size_pos _).le
  refine sum_nonneg fun s _ => mul_nonneg (count_atom_nn e n s) (sub_nonneg.mpr ?_)
  exact monotone_nat_of_le_succ (slope_rises (others e)) (Nat.sub_le n s)

theorem field_criterion (e : A) [Nontrivial (others e)] (hn : 0 < n) :
    cutoff (others e) n ≤ cutoff A n ↔
    (1 - u A) * gapMean A n ≤ restoration e n + u (others e) * slope A n := by
  have h₁ : size A * (1-u A) = size (others e) := by
    rw [mul_sub,mul_one,size_u,size_others]
  have h₂ : size A * (1-u (others e)) = size (others e) - u (others e) := by
    have h := size_u (others e)
    rw [size_others] at h ⊢
    linarith only [h]
  rw [cutoff,cutoff,div_le_div_iff₀ (slope_pos hn) (slope_pos hn),
    ←mul_le_mul_iff_right₀ (size_pos A),←mul_assoc,←mul_assoc,h₁,h₂,restoration_identity]
  constructor <;> intro h <;> linarith only [h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.restoration_identity
#print axioms Votes.Phase.Sparse.restoration_nn
#print axioms Votes.Phase.Sparse.field_criterion

