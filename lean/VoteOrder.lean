import VoteStrict
import Mathlib.Algebra.Order.Chebyshev

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

/-- An aligned unanimous sample has strictly positive mass advantage
when the larger share is strictly larger. -/
theorem win_strict (hn : 0 < n) (p : Dist A) {a b : A} (hp : p.val b < p.val a) :
    law (plurality (n := n)) p.val b < law (plurality (n := n)) p.val a := by
  have hab : a ≠ b := fun h => hp.ne (congrArg p.val h.symm)
  let e : Equiv.Perm (Sample A n) := label (Equiv.swap a b)
  let f := fun x : Sample A n => (plurality x).val a - (plurality x).val b
  let g := fun x => mass p.val x * f x
  have hflip (x : Sample A n) : f (e x) = -f x := by
    have ha := plurality_label (Equiv.swap a b) x a
    have hb := plurality_label (Equiv.swap a b) x b
    rw [Equiv.swap_apply_left] at ha
    rw [Equiv.swap_apply_right] at hb
    unfold f e
    rw [ha, hb, neg_sub]
  have hgood (x : Sample A n) (hc : count x b ≤ count x a) : 0 ≤ g x + g (e x) := by
    have hm : mass p.val (e x) ≤ mass p.val x := exchange p x hc hp.le
    unfold g
    rw [hflip, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    apply mul_nonneg (sub_nonneg.mpr hm)
    unfold f
    apply sub_nonneg.mpr
    by_cases hb : b ∈ winners x
    · have ha : a ∈ winners x :=
        (win_iff x a).mpr fun i => ((win_iff x b).mp hb i).trans hc
      simp only [plurality, if_pos hb, if_pos ha, le_refl]
    rw [loser_zero hb]
    exact Dist.nn _ _
  have hall (x : Sample A n) : 0 ≤ g x + g (e x) := by
    rcases le_total (count x b) (count x a) with hc|hc
    · exact hgood x hc
    have he : e (e x) = x := by
      ext k
      change Equiv.swap a b (Equiv.swap a b (x k)) = x k
      simp
    have hb := count_label (Equiv.swap a b) x b
    have ha := count_label (Equiv.swap a b) x a
    rw [Equiv.swap_apply_right] at hb
    rw [Equiv.swap_apply_left] at ha
    have hh := hgood (e x) (by unfold e; rwa [hb, ha])
    rwa [he, add_comm] at hh
  let z : Sample A n := fun _ => a
  have hz : winners z = {a} := by
    apply exact_winners z _ n (singleton_nonempty _)
    · simp [count, z]
    · intro j hj
      simp only [mem_singleton] at hj
      simpa [count, z, Ne.symm hj] using hn
  have hf : f z = 1 := by simp [f, singleton_winner z a hz, pure, hab]
  have hm : mass p.val (e z) < mass p.val z := by
    change (∏ _ : Fin n, p.val (Equiv.swap a b a)) < ∏ _ : Fin n, p.val a
    simpa using pow_lt_pow_left₀ hp (p.nn b) hn.ne'
  have hg : 0 < g z + g (e z) := by
    unfold g; rw [hflip, hf]; linarith
  have hsum : 0 < ∑ x, (g x + g (e x)) :=
    hg.trans_le (single_le_sum (f := fun x => g x + g (e x))
      (fun x _ => hall x) (mem_univ z))
  rw [sum_add_distrib, Equiv.sum_comp e g] at hsum
  rw [← sub_pos, law, law, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  change 0 < ∑ x, g x
  linarith

end Votes

#print axioms Votes.win_strict
