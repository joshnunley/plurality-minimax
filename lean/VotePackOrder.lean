import VotePackLoss

open Finset Function
noncomputable section
namespace Votes.Phase.Pack
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}

omit [Nontrivial A] in
theorem mass_swap (p : Dist A) (x : Sample A n) (hab : a ≠ b)
    (ha : 0 < p.val a) (hx : count x b ≤ count x a) :
    mass p.val (label (Equiv.swap a b) x) =
    mass p.val x * (p.val b / p.val a)^(count x a - count x b) := by
  let q := pull p (Equiv.swap a b)
  have decomp (r : Dist A) :
      mass r.val x = (r.val a ^ count x a * r.val b ^ count x b) *
        ∏ i ∈ (univ.erase a).erase b, r.val i ^ count x i := by
    rw [mass_counts, ← mul_prod_erase univ _ (mem_univ a),
      ← mul_prod_erase (univ.erase a) _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), mul_assoc]
  have hr : (∏ i ∈ (univ.erase a).erase b, q.val i ^ count x i) =
      ∏ i ∈ (univ.erase a).erase b, p.val i ^ count x i := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hb,ha'⟩ := mem_erase.mp hi
    simp only [q,pull,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp ha').1 hb]
  have hq : q.val a = p.val b := congrArg p.val (Equiv.swap_apply_left _ _)
  have hq' : q.val b = p.val a := congrArg p.val (Equiv.swap_apply_right _ _)
  have ht (v : ℝ) : v^count x a = v^count x b * v^(count x a - count x b) := by
    rw [←pow_add,Nat.add_sub_of_le hx]
  rw [←mass_label,decomp q,hr,hq,hq',decomp p,ht (p.val a),ht (p.val b),div_pow]
  field_simp

theorem more_loss (hbc : b ≠ c) (hbe : b ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (h : p.val e ≤ p.val c) (hb : 0 < p.val b) (hab : p.val b < p.val a) :
    ∑ x : Sample A n, mass p.val x * loss c e b x ≤
    ∑ x : Sample A n, mass p.val x * loss c e a x := by
  have ha := hb.trans hab
  have hne : a ≠ b := fun he => hab.ne (congrArg p.val he.symm)
  let w := fun x : Sample A n => (p.val b / p.val a)^(count x a-count x b)
  have hs : ∑ x : Sample A n, mass p.val x * loss c e b x =
      ∑ x : Sample A n, mass p.val x * (w x * loss c e a x) := by
    symm
    refine Fintype.sum_equiv (label (Equiv.swap a b)) _ _ fun x => ?_
    have h₁ := harm_label (Equiv.swap a b) x c a
    have h₂ := harm_label (Equiv.swap a b) x e a
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at h₁
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hae.symm hbe.symm] at h₂
    have heq : loss c e b (label (Equiv.swap a b) x) = loss c e a x := by rw [loss,loss,h₁,h₂]
    rw [heq]
    by_cases hz : loss c e a x = 0
    · simp [hz]
    rw [mass_swap p x hne ha ((win_iff _ _).mp (on_win hac hae hz) b),mul_assoc]
  have hw := loss_sum hac hae h (fun x : Sample A n => 1 - w x)
    (fun x => by simp only [w,count_fixed hac hae,count_fixed hbc hbe])
    (fun x _ => sub_nonneg.mpr (pow_le_one₀ (div_nonneg hb.le ha.le) ((div_le_one ha).mpr hab.le)))
  rw [hs]
  simp only [sub_mul,one_mul,mul_sub,sum_sub_distrib,sub_nonneg] at hw
  exact hw

theorem changes (hbc : b ≠ c) (hbe : b ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (h : p.val e ≤ p.val c) (hb : 0 < p.val b) (hab : p.val b < p.val a) :
    change (P A (n+1)) p (move c e) a ≤ change (P A (n+1)) p (move c e) b := by
  have hw := more_loss (n:=n) hbc hbe hac hae h hb hab
  simp only [loss_add,mul_sub,sum_sub_distrib] at hw
  rw [derivative_move,derivative_move]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold added
  linarith only [hw]

end Votes.Phase.Pack
#print axioms Votes.Phase.Pack.changes

