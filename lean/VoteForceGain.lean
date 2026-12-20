import VoteForceMarks

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

omit [DecidableEq A] [Nontrivial A] in
theorem const (p : Dist A) (n : ℕ) (z : ℝ) : mean (n:=n) p (fun _ => z) = z := by
  rw [mean,←sum_mul,sum_mass _ p.total,one_mul]

omit [Nontrivial A] in
theorem marked (p : Dist A) (s : Fin n → Bool) (a j : A) (f : Sample A n → ℝ) :
    mean p (fun x => marks s x j * f (keep a s x)) =
    times s * p.val j * mean p (fun x => f (keep a s x)) := by
  unfold marks times
  rw [mean]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases h : s i
  · simp
  simpa only [if_true,one_mul] using marked_position p a j f h

omit [Nontrivial A] in
theorem mean_count (p : Dist A) (j : A) (n : ℕ) :
    mean p (fun x : Sample A n => (count x j:ℝ)) = n * p.val j := by
  have h := marked p (n:=n) (fun _ => true) j j (fun _ => 1)
  simp only [mul_one,const] at h
  simpa [times,marks,pure,cast_count] using h

omit [Nontrivial A] in
theorem mean_marks (p : Dist A) (j : A) (s : Fin n → Bool) :
    mean p (fun x => marks s x j) = times s * p.val j := by
  simpa only [mul_one,const] using marked p s j j (fun _ => 1)

def residual (a : A) (s : Fin n → Bool) (x : Sample A n) :=
  (count x a:ℝ) - marks s x a

omit [Nontrivial A] in
theorem mean_residual (p : Dist A) (a : A) (s : Fin n → Bool) :
    mean p (residual a s) = (n-times s) * p.val a := by
  rw [sub_mul,←mean_count,←mean_marks]
  simp only [mean,residual,mul_sub,sum_sub_distrib]

omit [Nontrivial A] in
theorem residual_le (a : A) (s : Fin n → Bool) (x : Sample A n) :
    times s + residual a s x ≤ peak (keep a s x) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (count_le (keep a s x) a)
  rw [count_keep] at h
  simp only [pure,if_true,mul_one] at h
  rwa [add_comm]

theorem gain_eq (h : p.val a = p.val b) (hne : a ≠ b) (s : Fin n → Bool) :
    gain p a s b = mean p (fun x => ((peak (keep a s x):ℝ) - residual a s x) *
      (plurality (keep a s x)).val b) := by
  let f := fun y : Sample A n => (plurality y).val b
  have hz : mean p (fun x => marks s x a * f (keep a s x)) =
      mean p (fun x => marks s x b * f (keep a s x)) := by rw [marked,marked,h]
  have ht (x : Sample A n) : ((peak (keep a s x):ℝ) - residual a s x) * f (keep a s x) =
      ((count x b:ℝ) - count x a) * f (keep a s x) +
      (marks s x a * f (keep a s x) - marks s x b * f (keep a s x)) := by
    by_cases he : f (keep a s x) = 0
    · simp [he]
    rw [←plurality_top (keep a s x) b he,count_keep,residual,show (pure a).val b = 0 by
      simp [pure,hne]]
    ring
  change _ = mean p (fun x => ((peak (keep a s x):ℝ) - residual a s x) * f (keep a s x))
  simp_rw [ht]
  simp only [mean,mul_add,mul_sub _ (_ * _) (_ * _),sum_add_distrib,sum_sub_distrib]
  unfold mean at hz
  rw [hz,sub_self,add_zero]
  rfl

end Votes.Phase.Force
#print axioms Votes.Phase.Force.gain_eq

