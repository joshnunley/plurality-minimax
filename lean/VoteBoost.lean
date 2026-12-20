import VoteBlock

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

variable {l t : ℕ}

def best (u : A → ℕ) := univ.filter (fun i => u i = univ.sup u)

omit [Nontrivial A] [DecidableEq A] in
theorem best_iff (u : A → ℕ) (b : A) :
    b ∈ best u ↔ ∀ j, u j ≤ u b := by
  rw [best,mem_filter]
  constructor
  · intro h j
    rw [h.2]
    exact le_sup (mem_univ j)
  exact fun h => ⟨mem_univ _,le_antisymm (le_sup (mem_univ _)) (Finset.sup_le_iff.mpr fun j _ => h j)⟩

omit [Nontrivial A] [DecidableEq A] in
theorem best_pos (u : A → ℕ) (h : b ∈ best u) :
    0 < ((best u).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b,h⟩)

omit [Nontrivial A] in
theorem elect_eq (u : A → ℕ) (h : b ∈ best u) :
    election u b = ((best u).card:ℝ)⁻¹ := if_pos h

omit [Nontrivial A] in
theorem elect_zero (u : A → ℕ) (h : b ∉ best u) :
    election u b = 0 := if_neg h

omit [Nontrivial A] in
theorem boost_nn (a : A) (t : ℕ) (x : Sample A l) (j : A) :
    0 ≤ boosted a t x j := by
  simp only [boosted,election]
  split <;> positivity

theorem boost_total (a : A) (t : ℕ) (x : Sample A l) : ∑ j, boosted a t x j = 1 := by
  let u := addCount a t (count x)
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup univ univ_nonempty u
  have hp := best_pos u (b:=i) (mem_filter.mpr ⟨hi,he.symm⟩)
  change (∑ j, if j ∈ best u then ((best u).card:ℝ)⁻¹ else 0) = 1
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']

omit [Nontrivial A] in
theorem survives (hne : a ≠ b) {x : Sample A l}
    (h : b ∈ best (addCount a t (count x))) :
    count x a + t ≤ count x b ∧ b ∈ winners x ∧
      winners x ⊆ best (addCount a t (count x)) := by
  have hu (j : A) : addCount a t (count x) j ≤ count x b := by
    simpa only [addCount,if_neg hne,zero_add] using (best_iff _ _).mp h j
  have hv (j : A) : count x j ≤ addCount a t (count x) j := Nat.le_add_left _ _
  have hb : b ∈ winners x := (best_iff (count x) b).mpr fun j => (hv j).trans (hu j)
  refine ⟨by simpa [addCount,add_comm] using hu a,hb,fun i hi => (best_iff _ _).mpr ?_⟩
  exact fun j => (hu j).trans ((best_iff (count x) i |>.mp hi b).trans (hv i))

theorem weaken (hne : a ≠ b) (t : ℕ) (x : Sample A l) :
    boosted a t x b ≤ (plurality x).val b := by
  by_cases h : b ∈ best (addCount a t (count x))
  · obtain ⟨_,hb,hs⟩ := survives hne h
    rw [boosted,elect_eq _ h]
    change _ ≤ election (count x) b
    rw [elect_eq _ hb]
    exact inv_anti₀ (best_pos _ hb) (Nat.cast_le.mpr (card_le_card hs))
  rw [boosted,elect_zero _ h]
  exact Dist.nn _ _

end Votes.Phase.Force
#print axioms Votes.Phase.Force.weaken
#print axioms Votes.Phase.Force.boost_total

