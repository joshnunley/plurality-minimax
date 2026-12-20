import VoteWide

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force

omit [Nontrivial A] in
theorem elect_perm (u v : A → ℕ) (π : Equiv.Perm A) (he : ∀ i, v (π i) = u i) (i : A) :
    election v (π i) = election u i := by
  have h (j : A) : π j ∈ best v ↔ j ∈ best u := by
    rw [best_iff,best_iff,π.surjective.forall]
    simp only [he]
  have hc : (best v).card = (best u).card := by
    have hs : (best u).map π.toEmbedding = best v := by
      ext b
      obtain ⟨j,rfl⟩ := π.surjective b
      simpa using (h j).symm
    rw [←hs,card_map]
  change (if π i ∈ best v then ((best v).card:ℝ)⁻¹ else 0) =
    if i ∈ best u then ((best u).card:ℝ)⁻¹ else 0
  simp only [h,hc]

omit [Nontrivial A] in
theorem half_tied {u : A → ℕ} (h : j ≠ k) (hj : j ∈ best u) (hk : k ∈ best u) :
    election u k ≤ 1/2 := by
  have hu : ({j,k} : Finset A) ⊆ best u := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have ht : 2 ≤ (best u).card := by simpa [h] using card_le_card hu
  rw [elect_eq _ hk,one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast ht)

def credit (u : A → ℕ) (j : A) := election (addCount j 1 u) j / ((u j:ℝ)+1)

omit [Nontrivial A] in
theorem credit_swap (u v : A → ℕ) (π : Equiv.Perm A) (he : ∀ i, v (π i) = u i) (j : A) :
    credit v (π j) = credit u j := by
  have hx (i : A) : addCount (π j) 1 v (π i) = addCount j 1 u i := by
    simp only [addCount,he,Equiv.apply_eq_iff_eq]
  rw [credit,credit,he,elect_perm _ _ π hx]

omit [Nontrivial A] in
theorem credit_mono (u : A → ℕ) (h : u k ≤ u j) : credit u k ≤ credit u j := by
  rcases h.eq_or_lt with he | he
  · have h₁ (i : A) : u (Equiv.swap j k i) = u i := by
      by_cases hj : i=j
      · subst i; simpa using he
      by_cases hk : i=k
      · subst i; simpa using he.symm
      rw [Equiv.swap_apply_of_ne_of_ne hj hk]
    exact (show credit u k = credit u j by simpa using credit_swap u u (Equiv.swap j k) h₁ j).le
  have hne : j ≠ k := fun e => he.ne (congrArg u e.symm)
  by_cases hk : k ∈ best (addCount k 1 u)
  · have hb (i : A) : u i ≤ 1 + u k := by
      have h₁ := (best_iff _ _).mp hk i
      simp only [addCount,if_true] at h₁
      omega
    have ht : j ∈ best (addCount k 1 u) := by
      apply (best_iff _ _).mpr
      intro i
      apply ((best_iff _ _).mp hk i).trans
      simp only [addCount,if_true,if_neg hne.symm,zero_add]
      omega
    have hj : best (addCount j 1 u) = {j} := by
      ext i
      rw [best_iff,mem_singleton]
      constructor
      · intro hi
        by_contra h
        specialize hi j
        simp only [addCount,if_true,if_neg (Ne.symm h),zero_add] at hi
        have := hb i
        omega
      rintro rfl l
      specialize hb l
      simp only [addCount,if_true]
      split <;> subst_vars <;> omega
    have hw : election (addCount j 1 u) j = 1 := by
      rw [elect_eq _ (show j ∈ best (addCount j 1 u) by simp [hj]),hj]
      simp
    have h₁ : (u j:ℝ) ≤ 1 + u k := by exact_mod_cast hb j
    rw [credit,credit,hw,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (half_tied hne ht hk)
      (show 0 ≤ (u j:ℝ)+1 by positivity),h₁,Nat.cast_nonneg (α:=ℝ) (u k)]
  rw [credit,credit,elect_zero _ hk,zero_div]
  have h₁ : 0 ≤ election (addCount j 1 u) j := by unfold election;split <;> positivity
  exact div_nonneg h₁ (by positivity)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.credit_mono

