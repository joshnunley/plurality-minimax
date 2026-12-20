import VoteFront
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

variable {i a j : A} {p : Dist A}

theorem two_credits {u v b c w z f t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hw : c ≤ w)
    (hm : u*z ≤ v*c) (hf : -(b*z) * t ≤ f) :
    0 ≤ u*f + v*(b*w*t) := by
  linarith only [mul_le_mul_of_nonneg_left hf hu,
    mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_left hw hv))
      (mul_nonneg hb ht)]

theorem pay (p : Dist A) (hia : i ≠ a) (hji : j ≠ i) (haj : a ≠ j)
    (h : p.val i ≤ p.val j) (h' : p.val j ≤ p.val a)
    (x : Sample A n) (hbad : column p i a j x < 0) :
    0 ≤ column p i a j x + column p i a j (label (Equiv.swap a j) x) := by
  have hf := front_nn p hia (h.trans h') x
  have hl : front p i a x + correction p i a j x < 0 :=
    neg_of_mul_neg_right hbad (mass_nn p x)
  have hneg : correction p i a j x < 0 := by linarith only [hl,hf]
  have hj : count x i = count x j + 1 := by
    by_contra e
    rw [correction,if_neg e] at hneg
    exact (lt_irrefl _ hneg).elim
  have hn : harm x j i ≠ 0 := by
    intro hz
    rw [correction,if_pos hj,hz,mul_zero] at hneg
    exact (lt_irrefl _ hneg).elim
  have hnn : 0 ≤ harm x j i := sub_nonneg.mpr (other_vote x hji.symm)
  have ha := (win_iff _ _).mp (active hji hn) a
  have hne : count x a ≠ count x j := by
    intro eq
    have h1 := low_credit p hji haj h h' hj eq.le
    have h2 := runner_gap p (h.trans h') (show count x i = count x a + 1 by omega)
    have h3 : harm x j i ≤ harm x a i :=
      sub_le_sub_left (stronger_rival x hia hji.symm eq.ge) _
    have h4 : p.val i * p.val a * harm x j i ≤ front p i a x :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (p.nn _)) h3 hnn
        (mul_nonneg (p.nn _) ((p.nn _).trans h2))
    linarith only [h1,h4,hl]
  let e := Equiv.swap a j
  let y := label e x
  have hei : e i = i := Equiv.swap_apply_of_ne_of_ne hia hji.symm
  have hej : e j = a := Equiv.swap_apply_right _ _
  have hea : e a = j := Equiv.swap_apply_left _ _
  have hyi : count y i = count x i := by simpa only [hei] using count_label e x i
  have hya : count y a = count x j := by simpa only [hej] using count_label e x j
  have hyj : count y j = count x a := by simpa only [hea] using count_label e x a
  have hv : harm y a i = harm x j i := by simpa only [hej,hei] using harm_label e x j i
  have hw := runner_gap p (h.trans h') (show count y i = count y a + 1 by omega)
  have hy : column p i a j y =
      mass p.val y * (p.val i * gapWeight p i a y * harm x j i) := by
    rw [column,correction,if_neg (by omega : ¬ count y i = count y j + 1),add_zero,front,hv]
  change 0 ≤ column p i a j x + column p i a j y
  rw [hy,column]
  rcases ha.eq_or_lt with he|he
  · have hm : mass p.val x * p.val j = mass p.val y * p.val a := by
      have hm' := one_exchange p x haj (show count x a = count x j + 1 by omega)
      rw [Equiv.swap_comm] at hm'
      change p.val a * mass p.val y = p.val j * mass p.val x at hm'
      linarith only [hm']
    exact two_credits (mass_nn p x) (mass_nn p y) (p.nn i) hnn hw hm.le
      (tied_credit p hia hji haj h h' hj he)
  have hm : mass p.val x ≤ mass p.val y := by
    have hu := exchange p y (show count y j ≤ count y a by omega) h'
    have hx : label e y = x := by
      funext k
      change Equiv.swap a j (Equiv.swap a j (x k)) = x k
      simp
    change mass p.val (label e y) ≤ _ at hu
    rwa [hx] at hu
  exact two_credits (mass_nn p x) (mass_nn p y) (p.nn i) hnn hw
    (mul_le_mul_of_nonneg_right hm (p.nn _)) ((low_credit p hji haj h h' hj (by omega)).trans (le_add_of_nonneg_left hf))

theorem all_pairs (p : Dist A) (hia : i ≠ a) (hji : j ≠ i) (haj : a ≠ j)
    (h : p.val i ≤ p.val j) (h' : p.val j ≤ p.val a) :
    0 ≤ ∑ x : Sample A n, column p i a j x := by
  let f := column (n:=n) p i a j
  let e := label (n:=n) (Equiv.swap a j)
  have hs : 0 ≤ ∑ x, (f x + f (e x)) := by
    refine sum_nonneg fun x _ => ?_
    rcases lt_or_ge (f x) 0 with hh|hh
    · exact pay p hia hji haj h h' x hh
    rcases lt_or_ge (f (e x)) 0 with hk|hk
    · have hx : e (e x) = x := by
        funext k
        change Equiv.swap a j (Equiv.swap a j (x k)) = x k
        simp
      have hu : 0 ≤ f (e x) + f (e (e x)) := pay p hia hji haj h h' (e x) hk
      rwa [hx,add_comm] at hu
    exact add_nonneg hh hk
  rw [sum_add_distrib,Equiv.sum_comp e f] at hs
  change 0 ≤ ∑ x, f x
  linarith

end Votes.Phase
#print axioms Votes.Phase.all_pairs
