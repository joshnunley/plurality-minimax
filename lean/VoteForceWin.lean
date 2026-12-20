import VoteForcePeak

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

theorem force_better (a : A) (s : Fin n → Bool) (x : Sample A n) :
    (plurality x).val a ≤ (plurality (keep a s x)).val a := by
  have ho (j : A) (hj : j ≠ a) : count (keep a s x) j ≤ count x j := by
    apply card_le_card
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    simp only [keep] at h₂
    exact mem_filter.mpr ⟨h₁,by split at h₂ <;> first | exact h₂ | exact (hj h₂.symm).elim⟩
  have he : count x a ≤ count (keep a s x) a := by
    apply card_le_card
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h₁,by simp [keep,h₂]⟩
  by_cases ha : a ∈ winners x
  · have ht : a ∈ winners (keep a s x) := (win_iff _ _).mpr fun j => by
      by_cases hj : j=a
      · rw [hj]
      exact (ho j hj).trans (((win_iff _ _).mp ha j).trans he)
    apply compare_ties ha ht (Equiv.refl _)
    intro j hj
    change j ∈ winners x
    by_cases h : j = a
    · rwa [h]
    exact (win_iff _ _).mpr fun l => ((win_iff _ _).mp ha l).trans (he.trans
      (((win_iff _ _).mp hj a).trans (ho j h)))
  rw [loser_zero ha]
  exact Dist.nn _ _

theorem win_base (hn : 0 < n) (h : Flat p a) (s : Fin n → Bool) :
    p.val a ≤ win p a s a := by
  have he (j : A) : p.val j * law (P A n) p.val a = p.val a * law (P A n) p.val j := by
    rcases (p.nn j).eq_or_lt with hz|hp
    · rw [inactive hn p hz.symm,←hz,zero_mul,mul_zero]
    have hj := h j hp
    rw [hj,(win_mono (n:=n) p hj.le).antisymm (win_mono p hj.ge)]
  have hv := sum_congr (s₁:=univ) rfl (fun j _ => he j)
  rw [←sum_mul,p.total,one_mul,←mul_sum,sum_law _ _ p.total,mul_one] at hv
  exact hv.symm.le.trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (force_better a s x) (mass_nn p x))

theorem win_same {j : A} (h : p.val j = p.val b) (ha : a ≠ b) (hj : a ≠ j) (s : Fin n → Bool) :
    win p a s j = win p a s b := by
  refine Fintype.sum_equiv (label (Equiv.swap j b)) _ _ fun x => ?_
  have hh := keep_label s x a (Equiv.swap j b)
  rw [Equiv.swap_apply_of_ne_of_ne hj ha] at hh
  have hw := plurality_label (Equiv.swap j b) (keep a s x) j
  rw [Equiv.swap_apply_left] at hw
  simp only [eq_pull h,hh,hw]

theorem win_zero (hn : 0 < n) {j : A} (hj : p.val j = 0) (hne : a ≠ j) (s : Fin n → Bool) :
    win p a s j = 0 := by
  refine sum_eq_zero fun x _ => ?_
  by_cases h : (plurality (keep a s x)).val j = 0
  · simp [h]
  have hc : 0 < count (keep a s x) j :=
    (plurality_top _ j h).symm ▸ positive_peak hn _
  obtain ⟨k,hk⟩ := card_pos.mp hc
  have he := (mem_filter.mp hk).2
  simp only [keep] at he
  have hx : x k = j := by split at he <;> first | exact he | exact (hne he).elim
  have hz : mass p.val x = 0 := prod_eq_zero (mem_univ k) ((congrArg p.val hx).trans hj)
  rw [hz,zero_mul]

theorem win_sum (p : Dist A) (a : A) (s : Fin n → Bool) : ∑ j, win p a s j = 1 := by
  unfold win mean
  rw [sum_comm]
  simp_rw [←mul_sum,Dist.total,mul_one]
  exact sum_mass _ p.total

theorem win_le (p : Dist A) (a b : A) (s : Fin n → Bool) : win p a s b ≤ 1 :=
  (single_le_sum (f:=win p a s) (fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (mass_nn p _) (Dist.nn _ _))
    (mem_univ b)).trans_eq (win_sum p a s)

end Votes.Phase.Force
#print axioms Votes.Phase.Force.win_base

