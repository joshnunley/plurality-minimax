import VoteForceGain

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def maxMean (p : Dist A) (n : ℕ) := mean p fun x : Sample A n => (peak x:ℝ)
def after (p : Dist A) (a : A) (s : Fin n → Bool) :=
  mean p fun x => (peak (keep a s x):ℝ)

theorem concentrated (s : Fin n → Bool) (x : Sample A n) :
    times s * peak x ≤ ∑ j, marks s x j * peak (keep j s x) := by
  obtain ⟨b,hb⟩ := has_winner x
  have hm : count x b = peak x := (mem_filter.mp hb).2
  have he : ∑ j, marks s x j * (count (keep j s x) b:ℝ) =
      times s * peak x := by
    simp_rw [count_keep,mul_add]
    rw [sum_add_distrib,←sum_mul,marks_sum]
    simp [pure,hm]
    ring
  rw [←he]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (count_le _ _)) (marks_nn _ _ _)

theorem peak_mixture (p : Dist A) (s : Fin n → Bool) :
    times s * maxMean p n ≤ times s * ∑ j, p.val j * after p j s := by
  let F := fun y : Sample A n => (peak y:ℝ)
  have hm (j : A) : mean p (fun x => marks s x j * F (keep j s x)) = times s * (p.val j * after p j s) := by
    rw [marked,mul_assoc];rfl
  rw [mul_sum]
  simp_rw [←hm]
  unfold maxMean mean
  rw [sum_comm (s:=univ (α:=A)),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [←mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (concentrated s x) (mass_nn p x)

omit [Nontrivial A] in
theorem eq_pull (h : p.val a = p.val b) (x : Sample A n) :
    mass p.val (label (Equiv.swap a b) x) = mass p.val x := by
  unfold mass
  refine prod_congr rfl fun k _ => ?_
  change p.val (Equiv.swap a b (x k)) = _
  by_cases ha : x k = a
  · rw [ha,Equiv.swap_apply_left,h]
  by_cases hb : x k = b
  · rw [hb,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq A] [Nontrivial A] [Fintype A] in
theorem keep_label (s : Fin n → Bool) (x : Sample A n) (a : A) (π : Equiv.Perm A) :
    keep (π a) s (label π x) = label π (keep a s x) := by
  funext i
  change (if s i then π a else π (x i)) = π (if s i then a else x i)
  split <;> rfl

omit [Nontrivial A] in
theorem after_same (h : p.val a = p.val b) (s : Fin n → Bool) : after p a s = after p b s := by
  refine Fintype.sum_equiv (label (Equiv.swap a b)) _ _ fun x => ?_
  have hh := keep_label s x a (Equiv.swap a b)
  rw [Equiv.swap_apply_left] at hh
  simp only [eq_pull h,hh,peak_label]

def Flat (p : Dist A) (a : A) := ∀ j, 0 < p.val j → p.val j = p.val a

theorem peak_flat (h : Flat p a) (s : Fin n → Bool) : maxMean p n ≤ after p a s := by
  rcases (times_nn s).eq_or_lt with he|he
  · have hz : ∀ i, s i = false := by
      intro i
      cases h' : s i
      · rfl
      have hh := single_le_sum (f:=fun k => if s k then (1:ℝ) else 0)
        (fun k _ => by split <;> norm_num) (mem_univ i)
      rw [h',if_pos rfl] at hh
      exact (zero_lt_one.trans_le (hh.trans_eq he.symm)).false.elim
    have hv (x : Sample A n) : keep a s x = x := by funext i; simp [keep,hz]
    simp only [maxMean,after,hv,le_refl]
  apply le_of_mul_le_mul_left _ he
  apply (peak_mixture p s).trans_eq
  have hx (j : A) : p.val j * after p j s = p.val j * after p a s := by
    rcases (p.nn j).eq_or_lt with hz|hur
    · rw [←hz,zero_mul,zero_mul]
    rw [after_same (h _ hur)]
  simp_rw [hx]
  rw [←sum_mul,p.total,one_mul]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.peak_flat

