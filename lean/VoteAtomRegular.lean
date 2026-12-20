import VoteAtomNames

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem live_mass (hp : Profile p a b) :
    (((regulars p b).erase a).card:ℝ) * p.val b = 1-residualMass p b-p.val a := by
  have he (i : A) : (if p.val i = p.val b then p.val b else 0) +
      (if 0 < p.val i ∧ p.val i < p.val b then p.val i else 0) = p.val i := by
    rcases (p.nn i).eq_or_lt with hi|hi
    · simp [←hi,hp.2.1.ne]
    rcases (hp.2.2.2.1 i).eq_or_lt with h|h
    · simp [h]
    simp [h.ne,hi,h]
  have hz : (∑ j ∈ regulars p b, p.val b) + residualMass p b = 1 := by
    have h := sum_congr (show (univ : Finset A) = univ from rfl) (fun j _ => he j)
    rw [sum_add_distrib,←sum_filter,←sum_filter,p.total] at h
    have ht : univ.filter (fun i => 0 < p.val i ∧ p.val i < p.val b) = Pack.thin p b :=
      by ext i;simp [Pack.thin_iff]
    rw [ht] at h
    exact h
  rw [←sum_erase_add _ _ (show a ∈ regulars p b from
    mem_filter.mpr ⟨mem_univ _,hp.2.2.1⟩),sum_const,nsmul_eq_mul] at hz
  linarith only [hz,hp.2.2.1]

omit [Nontrivial A] in
theorem live_positive (hp : Profile p a b) :
    0 < (((regulars p b).erase a).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨b,mem_erase.mpr ⟨hp.1.symm,
    mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩)

theorem live_price (hp : Profile p a b) (hl : 0 < l) : p.val b ≤ chance p a l 0 b :=
  (price_compare hp hl 0).trans' (by rw [compare_zero hp,mul_one])

theorem live_cap (hp : Profile p a b) (hl : 0 < l) (hy : 0 < y)
    (hc : ∀ j, j ≤ l → bernoulliAtom l (p.val a) j ≤ y*(1-residualMass p b-p.val a)) :
    MarginCap p a b l (y*chance p a l 0 b) := by
  have he := live_mass hp
  have ht := mul_pos (live_positive hp) hp.2.1
  rw [he] at ht
  have hv : p.val a < 1 := by linarith only [ht,(residual_bounds hp).1]
  intro j
  apply le_of_mul_le_mul_left _ (live_positive hp)
  apply (margin_combine hp _ _).trans
  apply (rival_cap p a hv l j (mul_pos hy ht).le hc).trans
  rw [←he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (live_price hp hl) hy.le)
    (live_positive hp).le

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.live_mass
#print axioms Votes.Phase.Sparse.live_cap

