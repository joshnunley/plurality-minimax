import VoteMoments
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

namespace Poll
variable [DecidableEq A]

theorem err_second (p : Dist A) (i : A) (n : ℕ) :
    avg (n:=n) p (fun x => (err p i x)^2) = n * (p.val i*(1-p.val i)) := by
  induction n with
  | zero => simp [avg,err,count]
  | succ n ih =>
    have he (z : ℝ) : p.val i * (z-p.val i+1)^2 + (1-p.val i)*(z-p.val i)^2 =
        z^2+p.val i*(1-p.val i) := by ring
    rw [step p i (fun z => z ^ 2)]
    simp_rw [he]
    rw [add_avg,ih,const_avg,Nat.cast_succ]
    ring

theorem err_fourth (p : Dist A) (i : A) (n : ℕ) :
    avg (n:=n) p (fun x => (err p i x)^4) ≤ n*p.val i+3*n^2*(p.val i)^2 := by
  induction n with
  | zero => simp [avg,err,count]
  | succ n ih =>
    let a := p.val i
    have he (z : ℝ) : p.val i * (z-p.val i+1)^4 + (1-p.val i)*(z-p.val i)^4 =
        z^4 + 6*(a*(1-a))*z^2 + (4*a*(1-a)*(1-2*a))*z + a*(1-a)*(1-3*a*(1-a)) := by
      unfold a;ring
    rw [step p i (fun z => z ^ 4)]
    simp_rw [he]
    rw [add_avg,add_avg,add_avg,mul_avg,mul_avg,err_second,mean_zero,const_avg,Nat.cast_succ]
    have h0 := p.nn i
    have h1 := dist_le_one p i
    have h2 : 0 ≤ a*(1-a) := mul_nonneg h0 (sub_nonneg.mpr h1)
    have h3 : a*(1-a) ≤ a := by nlinarith [sq_nonneg a]
    have h4 := mul_self_le_mul_self h2 h3
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) n)
    have h6 : a*(1-a)*(1-3*a*(1-a)) ≤ a := by linarith only [h3,sq_nonneg (a*(1-a))]
    change 0 ≤ a at h0
    unfold a at *
    linarith only [ih,h5,h6,sq_nonneg (p.val i)]

theorem fourth_sum (p : Dist A) (n : ℕ) {a : ℝ} (ha : ∀ i, p.val i ≤ a) :
    avg (n:=n) p (fun x => ∑ i, (err p i x)^4) ≤ n + 3*n^2*a := by
  have he : avg (n:=n) p (fun x => ∑ i, (err p i x)^4) =
      ∑ i, avg (n:=n) p (fun x => (err p i x)^4) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [he]
  calc
    _ ≤ ∑ i, ((n:ℝ)*p.val i + 3*(n:ℝ)^2*(a*p.val i)) := by
      refine sum_le_sum fun i _ => (err_fourth p i n).trans ?_
      apply add_le_add (le_refl _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (ha i) (p.nn i)
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,p.total];ring

end Poll
end Votes
#print axioms Votes.Poll.err_second
#print axioms Votes.Poll.fourth_sum
