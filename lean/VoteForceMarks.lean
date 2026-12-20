import VoteForceTie

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def times (s : Fin n → Bool) : ℝ := ∑ i, if s i then 1 else 0

def marks (s : Fin n → Bool) (x : Sample A n) (j : A) : ℝ :=
  ∑ i, if s i then (pure (x i)).val j else 0

omit [Nontrivial A] in
theorem count_keep (a : A) (s : Fin n → Bool) (x : Sample A n) (j : A) :
    (count (keep a s x) j:ℝ) = count x j - marks s x j + times s * (pure a).val j := by
  rw [cast_count,cast_count,marks,times,sum_mul,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [h,keep,pure]

omit [Nontrivial A] in
theorem marks_sum (s : Fin n → Bool) (x : Sample A n) : ∑ j, marks s x j = times s := by
  unfold marks
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by cases h : s i <;> simp [Dist.total]

omit [Nontrivial A] in
theorem marks_nn (s : Fin n → Bool) (x : Sample A n) (j : A) : 0 ≤ marks s x j :=
  sum_nonneg fun _ _ => by split <;> first | exact Dist.nn _ _ | exact le_rfl

theorem times_nn (s : Fin n → Bool) : 0 ≤ times s :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [Nontrivial A] in
theorem marked_position (p : Dist A) (a j : A) (f : Sample A n → ℝ) {i : Fin n} (hi : s i = true) :
    ∑ x : Sample A n, mass p.val x * ((pure (x i)).val j * f (keep a s x)) =
      p.val j * mean p (fun x => f (keep a s x)) := by
  let T := fun (x : Sample A n) (y : Sample A n) => if keep a s x = y then (1:ℝ) else 0
  have hm (y : Sample A n) :
      ∑ x : Sample A n, mass p.val x * ((pure (x i)).val j * T x y) =
      p.val j * ∏ l, if s l then (pure a).val (y l) else p.val (y l) := by
    let g := fun (l : Fin n) (v : A) =>
      p.val v * ((if l=i then (pure v).val j else 1) *
      if (if s l then a else v) = y l then (1:ℝ) else 0)
    have hx (x : Sample A n) : mass p.val x * ((pure (x i)).val j * T x y) =
        ∏ l, g l (x l) := by
      have ht : T x y = ∏ l, if (if s l then a else x l) = y l then (1:ℝ) else 0 := by
        unfold T
        by_cases h : keep a s x = y
        · have hh (l : Fin n) : (if s l then a else x l) = y l := congrFun h l
          simp [h,hh]
        rw [if_neg h]
        obtain ⟨l,hl⟩ := Function.ne_iff.mp h
        exact (prod_eq_zero (mem_univ l) (if_neg hl)).symm
      simp only [ht,g,prod_mul_distrib,prod_ite_eq',mem_univ,if_true,mass]
    have he (l : Fin n) : (∑ v, g l v) =
        (if l=i then p.val j else 1) * (if s l then (pure a).val (y l) else p.val (y l)) := by
      by_cases h : l=i
      · subst l
        simp [g,hi,pure]
      cases hs : s l
      · simp [g,hs,h]
      simp only [g,h,hs,↓reduceIte,one_mul,←sum_mul,p.total,pure]
    simp_rw [hx]
    rw [←Fintype.prod_sum (κ:=fun _ : Fin n => A) g]
    simp_rw [he]
    rw [prod_mul_distrib,prod_ite_eq',if_pos (mem_univ _)]
  rw [mean,keep_sum p.total a s f,mul_sum]
  simp_rw [←mul_assoc,←hm,sum_mul]
  rw [sum_comm]
  simp [T,mul_assoc,ite_mul]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.marked_position

