import VoteAtomLaw

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem atom_same (p : Dist A) (hb : a ≠ b) (hc : a ≠ c) (he : p.val c = p.val b)
    (l k : ℕ) :
    At (winMass (l:=l) p a b 0) (gap a b) k =
      At (winMass (l:=l) p a c 0) (gap a c) k := by
  let π := Equiv.swap b c
  have ha : π a = a := Equiv.swap_apply_of_ne_of_ne hb hc
  have hbc : π b = c := Equiv.swap_apply_left _ _
  have hp : (pull p π).val = p.val := by
    funext i
    change p.val (π i) = _
    by_cases h : i=b
    · rw [h,hbc,he]
    by_cases h' : i=c
    · rw [h',show π c = b from Equiv.swap_apply_right _ _,he]
    rw [show π i = i from Equiv.swap_apply_of_ne_of_ne h h']
  refine Fintype.sum_equiv (label π) _ _ fun x => ?_
  have h₁ := count_label π x a
  have h₂ := count_label π x b
  have h₃ := plurality_label π x b
  rw [ha] at h₁
  rw [hbc] at h₂ h₃
  simp only [gap,winMass,boosted_zero,←mass_label,hp,h₁,h₂,h₃]

theorem margin_total (p : Dist A) (a : A) (l k : ℕ) (S : Finset A)
    (ha : a ∉ S) :
    (∑ j ∈ S, At (winMass (l:=l) p a j 0) (gap a j) k) ≤ rivalProb p a l k := by
  classical
  unfold At rivalProb
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : rivalEvent a k (count x)
  · rw [if_pos hx,mul_one]
    calc
      _ ≤ ∑ j ∈ S, winMass p a j 0 x := by
        refine sum_le_sum fun j _ => ?_
        split <;> first | exact le_rfl | exact winMass_nn _ _ _ _ _
      _ ≤ ∑ j, winMass p a j 0 x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => winMass_nn _ _ _ _ _
      _ = _ := by simp only [winMass,boosted_zero,←mul_sum,Dist.total,mul_one]
  rw [if_neg hx,mul_zero]
  refine le_of_eq (sum_eq_zero fun j hj => ?_)
  split
  · rename_i hg
    unfold winMass
    rw [boosted_zero]
    by_cases h : (plurality x).val j = 0
    · rw [h,mul_zero]
    have hw : j ∈ best (count x) := mem_filter.mpr ⟨mem_univ _,plurality_top x j h⟩
    have hle := (best_iff _ _).mp hw a
    unfold gap at hg
    exact False.elim (hx ⟨j,fun he => ha (he.symm ▸ hj),hw,by omega⟩)
  rfl

theorem margin_combine (hp : Profile p a b) (l k : ℕ) :
    (((regulars p b).erase a).card:ℝ) * At (winMass (l:=l) p a b 0) (gap a b) k ≤
      rivalProb p a l k := by
  have he (j : A) (hj : j ∈ (regulars p b).erase a) := atom_same p hp.1
    (mem_erase.mp hj).1.symm (mem_filter.mp (mem_erase.mp hj).2).2 l k
  have ht := margin_total p a l k ((regulars p b).erase a) (notMem_erase _ _)
  rw [sum_congr rfl (fun j hj => (he j hj).symm),sum_const,nsmul_eq_mul] at ht
  exact ht

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.margin_combine

