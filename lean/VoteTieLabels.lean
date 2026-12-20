import VoteTieAbel

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def regGap (a b : A) (x : Sample A n) :=
  ((count x b:ℝ) - count x a) * (plurality x).val b

def gapSum (a b e : A) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ x : Sample A n, f (count x e) * regGap a b x

theorem gap_perm (π : Equiv.Perm A) (a b e : A) (n : ℕ) (f : ℕ → ℝ) :
    gapSum a b e n f = gapSum (π a) (π b) (π e) n f := by
  refine Fintype.sum_equiv (label π) _ _ fun x => ?_
  simp only [regGap,count_label,plurality_label]

theorem gap_pair (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hij : i ≠ j) (hei : e ≠ i) (hej : e ≠ j) (n : ℕ) (f : ℕ → ℝ) :
    gapSum a b e n f = gapSum i j e n f := by
  let π := Equiv.swap b j
  have hb : π b = j := Equiv.swap_apply_left _ _
  have he : π e = e := Equiv.swap_apply_of_ne_of_ne heb hej
  have h₁ := gap_perm π a b e n f
  have h₂ := gap_perm (Equiv.swap (π a) i) (π a) j e n f
  have hx : j ≠ π a := hb ▸ π.injective.ne hab.symm
  have hy : e ≠ π a := he ▸ π.injective.ne hea
  rw [hb,he] at h₁
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hx hij.symm,
    Equiv.swap_apply_of_ne_of_ne hy hei] at h₂
  exact h₁.trans h₂

omit [Nontrivial A] in
theorem reg_sum (e : A) (g : A → ℝ) :
    ∑ i ∈ univ.erase e, g i = (∑ i, g i) - g e :=
  eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ e))

omit [Nontrivial A] in
theorem reg_card (e : A) : ((univ.erase e).card:ℝ) = size A - 1 := by
  rw [card_erase_of_mem (mem_univ e),card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨e⟩),
    Nat.cast_one]
  rfl

theorem reg_average (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ univ.erase e, ∑ i ∈ univ.erase e, gapSum i j e n f) =
    (size A - 1)*(size A - 2) * gapSum a b e n f := by
  have h (j : A) (hj : j ∈ univ.erase e) :
      (∑ i ∈ univ.erase e, gapSum i j e n f) = (size A-2)*gapSum a b e n f := by
    rw [←sum_erase_add _ _ hj]
    have hz : gapSum j j e n f = 0 := by simp [gapSum,regGap]
    rw [hz,add_zero,sum_congr (s₂:=(univ.erase e).erase j) rfl
      (fun i hi => (gap_pair hab hea heb (mem_erase.mp hi).1
        (mem_erase.mp (mem_erase.mp hi).2).1.symm (mem_erase.mp hj).1.symm n f).symm),
      sum_const,nsmul_eq_mul,card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨_,hj⟩),
      reg_card]
    ring
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,reg_card,mul_assoc]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gap_pair
#print axioms Votes.Phase.Sparse.reg_average

