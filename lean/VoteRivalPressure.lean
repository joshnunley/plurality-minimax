import VoteSecondShare

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem all_changes (p : Dist A) (j k : A) (n : ℕ) :
    ∑ i, change (P A (n+1)) p (move j k) i = 0 := by
  simp only [P,pivot_change,←mul_sum,sum_sub_distrib,pivot_total,sub_self,mul_zero]

theorem lower_pressure (ha : Leads p a) (h : Pack.second p a j) (hak : a ≠ k)
    (hp : p.val k < p.val j) (hs : countScale n (p.val a) ≤ 1) :
    (p.val a-p.val j)*change (P A (n+1+1)) p (move j k) a + (p.val j-p.val k)/2 ≤
      ∑ i, p.val i * change (P A (n+1+1)) p (move j k) i := by
  let D := change (P A (n+1+1)) p (move j k)
  have hne : k ≠ j := fun e => hp.ne (congrArg p.val e)
  have hd : 1/2 ≤ -D k := by
    have hl := own_sharp ha (Nat.succ_pos n) hne
    rw [Nat.cast_succ,reverse_change (P A (n+1+1)) p k j] at hl
    unfold countScale at hs
    unfold D
    linarith only [hl,hs]
  have hsum : ∑ i, (p.val i-p.val j)*D i = ∑ i, p.val i*D i := by
    have hz : ∑ i, D i = 0 := all_changes _ _ _ _
    simp only [sub_mul,sum_sub_distrib,←mul_sum,hz,mul_zero,sub_zero]
  have h₀ (i : A) (hi : i ∈ univ.erase a) : 0 ≤ (p.val i-p.val j)*D i := by
    by_cases hij : i=j
    · simp [hij]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h i (mem_erase.mp hi).1))
      ((transfers (show 0 < n+1+1 by omega)).weak p j k hp.le i hij)
  have h₁ := single_le_sum h₀ (mem_erase.mpr ⟨hak.symm,mem_univ k⟩)
  rw [←sum_erase_add univ _ (mem_univ a)] at hsum
  change (p.val a-p.val j)*D a + (p.val j-p.val k)/2 ≤ ∑ i, p.val i*D i
  linarith only [h₁,hsum,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hp.le)]

theorem sharp_flatten (hn : 7 ≤ n) (ha : Leads p a) (h : Pack.second p a j)
    (haj : a ≠ j) (hak : a ≠ k) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hw : Worst (P A (n+1+1)) d p a) (hs : countScale n (p.val a) ≤ 1) :
    p.val j ≤ p.val k := by
  by_contra! hp
  have h₀ := stationary_side hw haj hak ((p.nn k).trans_lt hp)
  have h₁ := lower_pressure ha h hak hp hs
  have h₂ := strong_gap hn hs h hp
  have h₃ := leader_change p haj hak hp.le hs
  have hx : 0 ≤ d+(p.val a-p.val j) := add_nonneg hd (sub_nonneg.mpr (ha j))
  have hy : d+(p.val a-p.val j) ≤ 57/56 := by
    linarith only [hu,(size_limit hn (p.nn a) hs).1,p.nn j]
  linarith only [h₀,h₁,h₂,hp,mul_le_mul_of_nonneg_left h₃ hx,
    mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hp.le)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.lower_pressure
#print axioms Votes.Phase.Sparse.sharp_flatten

