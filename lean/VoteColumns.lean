import VoteWeight
import VoteFlow
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small
variable {i a j : A} {p : Dist A} {s : Finset A}

def front (p : Dist A) (i a : A) (x : Sample A n) :=
  p.val i * gapWeight p i a x * harm x a i

def correction (p : Dist A) (i a j : A) (x : Sample A n) :=
  if count x i = count x j + 1 then
    ((p.val j - p.val i) * gapWeight p i a x -
      p.val j * (p.val a + if a = j then p.val i else 0)) * harm x j i
  else 0

def column (p : Dist A) (i a j : A) (x : Sample A n) :=
  mass p.val x * (front p i a x + correction p i a j x)

omit [Nontrivial A] in
theorem equal_mass (p : Dist A) (x : Sample A n) {a b : A} (hc : count x a = count x b) :
    mass p.val (label (Equiv.swap a b) x) = mass p.val x := by
  rw [mass_counts,mass_counts]
  refine prod_congr rfl fun j _ => ?_
  have h := count_label (Equiv.swap a b) x (Equiv.swap a b j)
  rw [Equiv.swap_apply_self] at h
  rw [h]
  by_cases he : j = a
  · subst j;simp [hc]
  by_cases he' : j = b
  · subst j;simp [hc]
  rw [Equiv.swap_apply_of_ne_of_ne he he']

theorem correction_swap (p : Dist A) (x : Sample A n) (hia : i ≠ a) (hji : j ≠ i) :
    let y := label (Equiv.swap j i) x
    mass p.val x * correction p i a j x =
      (mass p.val y * (p.val i * gapWeight p i a y) -
        mass p.val x * (p.val i * gapWeight p i a x)) * harm x j i := by
  intro y
  have hy : count y i = count x j := by
    simpa only [Equiv.swap_apply_left] using count_label (Equiv.swap j i) x j
  have hy' : count y j = count x i := by
    simpa only [Equiv.swap_apply_right] using count_label (Equiv.swap j i) x i
  have hya : a ≠ j → count y a = count x a := fun h => by
    simpa only [Equiv.swap_apply_of_ne_of_ne h hia.symm] using count_label (Equiv.swap j i) x a
  by_cases hh : harm x j i = 0
  · simp [correction,hh]
  obtain ⟨h₁,h₂⟩ := harm_support x hji.symm hh
  by_cases he : count x i = count x j + 1
  · have hm : p.val i * mass p.val y = p.val j * mass p.val x :=
      one_exchange p x hji.symm he
    have hw : gapWeight p i a y = gapWeight p i a x -
        (p.val a + if a = j then p.val i else 0) := by
      by_cases h : a = j
      · subst j;simp only [gapWeight,hy,hy',he,Nat.cast_add,Nat.cast_one,if_true]; ring
      simp only [gapWeight,hy,hya h,he,Nat.cast_add,Nat.cast_one,if_neg h];ring
    rw [correction,if_pos he,hw,←mul_assoc (mass p.val y),mul_comm (mass p.val y),hm]
    ring
  have hc : count x j = count x i := by omega
  have hm : mass p.val y = mass p.val x := equal_mass p x hc
  have ha : count y a = count x a := by
    by_cases h : a = j
    · subst j;exact hy'.trans hc.symm
    exact hya h
  rw [correction,if_neg he]
  simp only [hm,gapWeight,ha,hy,hc,sub_self,zero_mul,mul_zero]

theorem column_total (p : Dist A) (hia : i ≠ a) (j : A) :
    ∑ x : Sample A n, column p i a j x =
    ∑ x : Sample A n, mass p.val x * (p.val i * gapWeight p i a x) *
      (harm x a i + harm x i j - harm x j i) := by
  by_cases e : j = i
  · subst j; exact sum_congr rfl fun x _ => by simp [column,correction,front];ring
  let f := fun x : Sample A n => mass p.val x * (p.val i * gapWeight p i a x) * harm x i j
  let σ := label (n:=n) (Equiv.swap j i)
  have hc (x : Sample A n) : column p i a j x = mass p.val x * (p.val i * gapWeight p i a x) *
      (harm x a i + harm x i j - harm x j i) + f (σ x) - f x := by
    have hh : harm (σ x) i j = harm x j i := by
      simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using harm_label (Equiv.swap j i) x j i
    rw [column,mul_add,correction_swap p x hia e,front]
    unfold f
    rw [hh]
    unfold σ;ring
  simp_rw [hc]
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp σ f,add_sub_cancel_right]

end Votes.Phase
#print axioms Votes.Phase.column_total
