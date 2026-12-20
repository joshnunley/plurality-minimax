import VoteForcedPrice

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def residualMass (p : Dist A) (b : A) := ∑ j ∈ Pack.thin p b, p.val j

theorem loss_lb (hp : Profile p a b) (hl : 0 < l) (t : ℕ) :
    (1 - residualMass p b) * (chance p a l 0 b - chance p a l t b) ≤
      p.val b * (1-compareAt p a b l t) := by
  let L := fun j => chance p a l 0 j - chance p a l t j
  have hz (j : A) (hj : a ≠ j) (he : p.val j = p.val b) (r : ℕ) :
      chance p a l r j = chance p a l r b := by
    have h₁ := relative_forced p hp.1 hj he.le hl r
    have h₂ := relative_forced p hj hp.1 he.ge hl r
    rw [he] at h₁ h₂
    exact le_antisymm (le_of_mul_le_mul_left h₁ hp.2.1) (le_of_mul_le_mul_left h₂ hp.2.1)
  have h (j : A) (hj : j ∈ univ.erase a) :
      (p.val j - (if j ∈ Pack.thin p b then p.val j else 0))*L b ≤ p.val b*L j := by
    have hne := (mem_erase.mp hj).1.symm
    have h₀ := mul_nonneg hp.2.1.le (sub_nonneg.mpr (chance_le p hne l t))
    split_ifs with hthin
    · rw [sub_self,zero_mul];exact h₀
    rw [sub_zero]
    rcases (p.nn j).eq_or_lt with hjp|hjp
    · rw [←hjp,zero_mul];exact h₀
    have he := (hp.2.2.2.1 j).eq_or_lt.resolve_right (fun hx =>
      hthin (Pack.thin_iff.mpr ⟨hjp,hx⟩))
    rw [he]
    unfold L
    rw [hz _ hne he,hz _ hne he]
  have hs := sum_le_sum h
  have he : (univ.erase a).filter (fun j => j ∈ Pack.thin p b) = Pack.thin p b := by
    ext j
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun hj => mem_erase.mpr ⟨fun hj' => (Pack.thin_iff.mp hj).2.ne
      ((congrArg p.val hj').trans hp.2.2.1),mem_univ _⟩
  have hv : (∑ j ∈ univ.erase a, p.val j) = 1-p.val b := by
    rw [←hp.2.2.1,eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),Dist.total]
  have hq (r : ℕ) : (∑ j ∈ univ.erase a, chance p a l r j) = 1-chance p a l r a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),total_chance]
  rw [←sum_mul,←mul_sum,sum_sub_distrib,←sum_filter,he,hv] at hs
  unfold L at hs
  rw [sum_sub_distrib,hq,hq] at hs
  have heq := compare_zero hp l
  unfold compareAt at heq
  unfold residualMass compareAt
  linarith only [hs,congrArg (fun z : ℝ => p.val b*z) heq]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.loss_lb

