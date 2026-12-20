import VotePeakExcess

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

def lowerExp (s : ℝ) : ℝ := 1-s+s^2/2-s^3/6
def pairs (n : ℕ) (v : ℝ) : ℝ := (n:ℝ)*(n-1:ℝ)*v/2

theorem lowerExp_step (hx : 0 ≤ x) (hy : 0 ≤ y) :
    lowerExp (x+y) - y^2/2 ≤ (1-y)*lowerExp x := by
  unfold lowerExp
  linarith only [mul_nonneg (pow_nonneg hx 3) hy, mul_nonneg hx (sq_nonneg y),pow_nonneg hy 3]

theorem lowerExp_half (hu : x ≤ 1/2) :
    29/48 ≤ lowerExp x := by
  have h := sub_nonneg.mpr hu
  unfold lowerExp
  linarith only [h,mul_nonneg h (sq_nonneg x),mul_nonneg h h]

theorem pairs_nn (n : ℕ) (hx : 0 ≤ x) : 0 ≤ pairs n x := by
  cases n with
  | zero => simp [pairs]
  | succ n =>
    rw [pairs,Nat.cast_succ,add_sub_cancel_right]
    positivity

theorem pairs_succ (n : ℕ) (x : ℝ) :
    pairs (n+1) x = pairs n x + n*x := by
  rw [pairs,pairs,Nat.cast_succ];ring

omit [Nontrivial A] in
theorem clean_mean [Nonempty A] (hn : (n:ℝ)*u A ≤ 1) :
    lowerExp (pairs n (u A)) - (n:ℝ)^3*(u A)^2/6 ≤ avg (uniform A) (clean (n:=n)) := by
  induction n with
  | zero =>
    have h (x : Sample A 0) : (1:ℝ) ≤ clean x := by
      have he : peak x ≤ 1 := Finset.sup_le_iff.mpr fun _ _ =>
        (card_filter_le _ _).trans (by simp)
      simp [clean,he]
    simpa [lowerExp,pairs,const_avg] using avg_le (uniform A) h
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    have h := (u_pos A).le
    have hr : (n:ℝ)*u A ≤ 1 := by linarith
    have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h
    have hu := (mul_le_mul_of_nonneg_left (ih hr) (sub_nonneg.mpr hr)).trans (fresh_prob (A:=A) n)
    rw [pairs_succ]
    linarith only [hu,lowerExp_step (pairs_nn n h) hm, sq_nonneg (u A),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (u A)),
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4) (pow_nonneg h 3)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.clean_mean

