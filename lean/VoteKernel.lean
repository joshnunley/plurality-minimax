import VoteBox
import VoteMarked

open Finset Function
noncomputable section
namespace Votes.Caps

abbrev Coefs := ℕ → ℝ

def times (f g : Coefs) (n : ℕ) :=
  ∑ i ∈ range (n+1), f i * g (n-i)

def derivC (f : Coefs) : Coefs := fun n => ((n:ℝ)+1) * f (n+1)

theorem times_step (f g : Coefs) (n : ℕ) :
    derivC (times f g) n = times (derivC f) g n + times f (derivC g) n := by
  have h₁ : ∑ i ∈ range (n+1+1), (i:ℝ) * (f i * g (n+1-i)) =
      times (derivC f) g n := by
    rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero,times]
    refine sum_congr rfl fun i _ => ?_
    rw [derivC,Nat.cast_succ,Nat.add_sub_add_right]
    ring
  have h₂ : ∑ i ∈ range (n+1+1), ((n+1-i:ℕ):ℝ) * (f i * g (n+1-i)) =
      times f (derivC g) n := by
    rw [sum_range_succ,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,times]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [derivC,show n+1-i=n-i+1 by omega,Nat.cast_succ]
    ring
  rw [←h₁,←h₂,←sum_add_distrib,derivC,times,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ n+1 by omega),Nat.cast_succ]
  ring

variable {A : Type}

def piece (z : ℝ) (w : Coefs) : Coefs := fun i => atom z i * w i

def kernel (p : A → ℝ) (w : A → Coefs) : List A → Coefs
  | [] => fun n => if n = 0 then 1 else 0
  | a::S => times (piece (p a) (w a)) (kernel p w S)

theorem piece_step (z : ℝ) (w : Coefs) (n : ℕ) :
    derivC (piece z w) n = z * piece z (fun i => w (i+1)) n := by
  have h := atom_step z n (by omega)
  rw [Int.cast_natCast] at h
  rw [derivC,piece,piece,Nat.cast_succ,← mul_assoc,h,mul_assoc]

theorem kernel_congr (p : A → ℝ) {w v : A → Coefs} {S : List A}
    (h : ∀ a ∈ S, w a = v a) : kernel p w S = kernel p v S := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [kernel,kernel,h a (by simp),ih (fun b hb => h b (by simp [hb]))]

variable [DecidableEq A]

def bump (w : A → Coefs) (a b : A) : Coefs :=
  fun i => w b ((if a = b then 1 else 0) + i)

theorem bump_self (w : A → Coefs) (a : A) : bump w a a = fun i => w a (i+1) := by
  funext i
  simp [bump,add_comm]

theorem bump_other (w : A → Coefs) {a b : A} (h : a ≠ b) : bump w a b = w b := by
  funext i;simp [bump,h]

theorem bump_head (p : A → ℝ) (w : A → Coefs) {a : A} {S : List A}
    (ha : a ∉ S) (n : ℕ) :
    p a * kernel p (bump w a) (a::S) n =
    times (derivC (piece (p a) (w a))) (kernel p w S) n := by
  have hh : kernel p (bump w a) S = kernel p w S :=
    kernel_congr p fun b hb => bump_other w (fun he => ha (he.symm ▸ hb))
  rw [kernel,hh,bump_self,times,times,mul_sum]
  exact sum_congr rfl fun i _ => by rw [piece_step,mul_assoc]

end Votes.Caps
#print axioms Votes.Caps.times_step

