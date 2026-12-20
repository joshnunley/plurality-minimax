import VoteTies

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Pair samples under a single exchange of names. For an antisymmetric
statistic, a sign on the half with larger count at a implies the sign in
expectation when a has the larger share. -/
theorem pair_comparison (p : Dist A) {a b : A} (hp : p.val b ≤ p.val a)
    (f : Sample A n → ℝ)
    (flip : ∀ x, f (label (Equiv.swap a b) x) = -f x)
    (pos : ∀ x, count x b ≤ count x a → 0 ≤ f x) :
    0 ≤ ∑ x, mass p.val x * f x := by
  let e : Equiv.Perm (Sample A n) := label (Equiv.swap a b)
  let g := fun x => mass p.val x * f x
  have hgood (x : Sample A n) (hc : count x b ≤ count x a) : 0 ≤ g x + g (e x) := by
    have hm : mass p.val (e x) ≤ mass p.val x := exchange p x hc hp
    have he : f (e x) = -f x := flip x
    unfold g
    rw [he, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr hm) (pos x hc)
  have h : 0 ≤ ∑ x, (g x + g (e x)) := by
    apply sum_nonneg
    intro x _
    rcases le_total (count x b) (count x a) with hc|hc
    · exact hgood x hc
    have hs (i : A) : count (e x) (Equiv.swap a b i) = count x i :=
      count_label (Equiv.swap a b) x i
    have he : e (e x) = x := by
      ext k
      change Equiv.swap a b (Equiv.swap a b (x k)) = x k
      simp
    have hb := hs b
    have ha := hs a
    rw [Equiv.swap_apply_right] at hb
    rw [Equiv.swap_apply_left] at ha
    have hh := hgood (e x) (by rwa [hb, ha])
    rwa [he, add_comm] at hh
  rw [sum_add_distrib, Equiv.sum_comp e g] at h
  change 0 ≤ ∑ x, g x
  linarith

variable [Nonempty A]

theorem win_mono (p : Dist A) {a b : A} (hp : p.val b ≤ p.val a) :
    law (plurality (n := n)) p.val b ≤ law (plurality (n := n)) p.val a := by
  have hs (x : Sample A n) (i : A) := plurality_label (Equiv.swap a b) x i
  unfold law
  rw [← sub_nonneg, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply pair_comparison p hp
  · intro x
    have ha := hs x a
    have hb := hs x b
    rw [Equiv.swap_apply_left] at ha
    rw [Equiv.swap_apply_right] at hb
    rw [ha, hb, neg_sub]
  · intro x h
    apply sub_nonneg.mpr
    by_cases hb : b ∈ winners x
    · have ha : a ∈ winners x :=
        (win_iff x a).mpr fun i => ((win_iff x b).mp hb i).trans h
      simp only [plurality, if_pos hb, if_pos ha, le_refl]
    rw [loser_zero hb]
    exact Dist.nn _ _

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem label_add (π : Equiv.Perm A) (x : Sample A n) (a : A) :
    label π (addVote a x) = addVote (π a) (label π x) := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [label, addVote]
  · simp [label, addVote]

theorem added_mono (p : Dist A) {a b j : A} (hp : p.val b ≤ p.val a) (hj : j ≠ a) :
    added p n a j ≤ added p n b j := by
  by_cases hb : j = b
  · subst j
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (own_vote x a b) (mass_nn p x)
  unfold added
  rw [← sub_nonneg, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply pair_comparison p hp
  · intro x
    have he (c : A) := plurality_label (Equiv.swap a b) (addVote c x) j
    have ha := he a
    have hb' := he b
    rw [label_add, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj hb] at ha
    rw [label_add, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj hb] at hb'
    rw [ha, hb', neg_sub]
  · exact fun x hc => sub_nonneg.mpr (stronger_rival x hj hb hc)

end Votes

#print axioms Votes.win_mono
#print axioms Votes.added_mono
