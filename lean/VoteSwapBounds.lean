import VoteOverlap
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

open Comparison
variable [DecidableEq A]

theorem swap_joint (p : Dist A) {a b : A} (h : a ≠ b) :
    joint p (pull p (Equiv.swap a b)) = 1 -
      (p.val a - p.val b)^2 / (p.val a + p.val b) := by
  have he : ∑ k ∈ (univ.erase a).erase b, harm (p.val k) ((pull p (Equiv.swap a b)).val k) =
      ∑ k ∈ (univ.erase a).erase b, p.val k := by
    apply sum_congr rfl
    intro k hk
    have hk' := mem_erase.mp hk
    simp only [pull,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hk'.2).1 hk'.1]
    exact hself (p.nn _)
  have ht := p.total
  rw [← add_sum_erase univ _ (mem_univ a),← add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩)] at ht
  rw [joint,← add_sum_erase univ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),he]
  simp only [pull,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [hsym (p.val b)]
  have hs : 2 * harm (p.val a) (p.val b) = (p.val a+p.val b) -
      (p.val a-p.val b)^2 / (p.val a+p.val b) := by
    rcases (add_nonneg (p.nn a) (p.nn b)).eq_or_lt with h0|h0
    · simp [harm, ← h0]
    unfold harm
    field_simp
    ring
  linarith only [ht,hs]

variable [Nonempty A]
local notation "Pl" => plurality (A := A) (n := n)

theorem sharp_swap (p : Dist A) {a b : A} (h : a ≠ b) :
    (law Pl p.val a - law Pl p.val b)^2 ≤
      1 - (1 - (p.val a - p.val b)^2 / (p.val a + p.val b)) ^ n := by
  have ht := (testing_bound Pl p (pull p (Equiv.swap a b)) a).trans
    (sub_le_sub_left (tensor p (Equiv.swap a b) (fun k => Equiv.swap_apply_self a b k) n) 1)
  rwa [law_label,Equiv.swap_apply_left,swap_joint p h] at ht

theorem swap_linear (p : Dist A) {a b : A} (h : a ≠ b) :
    (law Pl p.val a - law Pl p.val b)^2 * (p.val a + p.val b) ≤
      n * (p.val a - p.val b)^2 := by
  have ht := sharp_swap (n:=n) p h
  let v := (p.val a - p.val b)^2 / (p.val a+p.val b)
  have hv : 0 ≤ 1 - v := by
    rw [show 1 - v = joint p (pull p (Equiv.swap a b)) from (swap_joint p h).symm]
    exact sum_nonneg fun _ _ => hnn (p.nn _) ((pull p _).nn _)
  have hg := one_add_mul_le_pow (a := -v) (by linarith) n
  rw [← sub_eq_add_neg] at hg
  rcases (add_nonneg (p.nn a) (p.nn b)).eq_or_lt with hz|hz
  · rw [← hz, mul_zero];positivity
  apply (le_div_iff₀ hz).mp
  rw [mul_div_assoc]
  change _ ≤ (n:ℝ) * v
  change _ ≤ 1 - (1 - v)^n at ht
  linarith only [hg,ht]

end Votes
#print axioms Votes.sharp_swap
#print axioms Votes.swap_linear
