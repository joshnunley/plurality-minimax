import VoteShort
import Mathlib.Data.Fintype.Fin
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

namespace Poll

def avg (p : Dist A) (f : Sample A n → ℝ) := ∑ x, mass p.val x * f x

theorem const_avg (p : Dist A) (n : ℕ) (c : ℝ) :
    avg (n:=n) p (fun _ => c) = c := by
  rw [avg,← sum_mul, sum_mass _ p.total, one_mul]

theorem add_avg (p : Dist A) (f g : Sample A n → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem mul_avg (p : Dist A) (c : ℝ) (f : Sample A n → ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  simp only [avg,mul_left_comm c,mul_sum]

theorem avg_le (p : Dist A) {f g : Sample A n → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mass_nn p x)

theorem avg_cons (p : Dist A) (f : Sample A (n+1) → ℝ) :
    avg p f = avg (n:=n) p (fun x => ∑ a, p.val a * f (Fin.cons a x)) := by
  calc
    _ = ∑ z : A × Sample A n, p.val z.1 * mass p.val z.2 * f (Fin.cons z.1 z.2) := by
      symm
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) _ _ fun z => ?_
      simp [mass,Fin.prod_univ_succ]
      exact Or.inl rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm, avg]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring

variable [DecidableEq A]

def err (p : Dist A) (i : A) (x : Sample A n) := (count x i : ℝ) - n * p.val i

theorem err_cons (p : Dist A) (i : A) (x : Sample A n) (j : A) :
    err p i (Fin.cons j x : Sample A (n+1)) = err p i x - p.val i + if j = i then 1 else 0 := by
  rw [err,err,cast_count,cast_count,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem step (p : Dist A) (i : A) (f : ℝ → ℝ) (n : ℕ) :
    avg (n:=n+1) p (fun x => f (err p i x)) = avg (n:=n) p (fun x =>
      p.val i * f (err p i x-p.val i+1) + (1-p.val i)*f (err p i x-p.val i)) := by
  rw [avg_cons]
  congr 1
  funext x
  have he (j : A) : p.val j * f (err p i (Fin.cons j x : Sample A (n+1))) =
      p.val j * f (err p i x-p.val i) +
      if j = i then p.val i * (f (err p i x-p.val i+1) - f (err p i x-p.val i)) else 0 := by
    rw [err_cons]
    by_cases hj : j = i
    · subst j;simp;ring
    · simp [hj]
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,p.total]
  simp
  ring

theorem mean_zero (p : Dist A) (i : A) (n : ℕ) :
    avg (n:=n) p (err p i) = 0 := by
  induction n with
  | zero => simp [avg,err,count]
  | succ n ih =>
    rw [step p i (fun z => z)]
    have he (z : ℝ) : p.val i * (z-p.val i+1) + (1-p.val i)*(z-p.val i) = z := by ring
    simp_rw [he]
    exact ih

end Poll
end Votes
#print axioms Votes.Poll.mean_zero
