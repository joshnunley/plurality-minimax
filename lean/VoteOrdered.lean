import VoteHeld
import VoteFold

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {k l g w h : ℕ} {x r : ℝ}

/-- Unnormalized cost of a pair of rows after ordering the incumbent
counts and their two gaps. -/
def pair (x r : ℝ) (l h g w : ℕ) :=
  row x r (l+h) * row x r l * (r^g-r^w) *
    ((h:ℝ)*diff q.hit q.hit (l+h) l g w +
     (Group.a l h * diff q.hit q.join (l+h) l g w +
      Group.c l h * diff q.join q.hit (l+h) l g w) / x +
     (h:ℝ)*(l+h)*l / x^2 * diff q.join q.join (l+h) l g w)

def Z (x r : ℝ) (k g : ℕ) :=
  row x r k * fall k g * (q.hit k g + k/x * q.join k g)

/-- Logarithmic derivative numerator x times the derivative. -/
def Zdot (x r : ℝ) (k g : ℕ) :=
  row x r k * fall k g * ((k:ℝ)*q.hit k g + ((k:ℝ)-1)*(k/x)*q.join k g)

def ordered (x r : ℝ) (k l g w : ℕ) :=
  (r^g-r^w) * (q.Zdot x r k g * q.Z x r l w -
    (if k=l then 0 else q.Z x r k g * q.Zdot x r l w))

theorem pair_eq (x r : ℝ) (l h g w : ℕ) :
    q.ordered x r (l+h) l g w + q.ordered x r (l+h) l w g = q.pair x r l h g w := by
  unfold ordered pair Zdot Z diff Group.c Group.a
  by_cases he : h = 0
  · subst h
    simp only [Nat.add_zero,if_true,Nat.zero_sub,Nat.cast_zero,div_eq_mul_inv]
    ring
  simp only [if_neg (show l+h ≠ l by omega),Nat.cast_add,Nat.cast_sub (show 1 ≤ h by omega),
    Nat.cast_one,div_eq_mul_inv]
  ring

def detRow (x r : ℝ) (k l : ℕ) :=
  ∑ g ∈ range (q.n+1), ∑ w ∈ range (q.n+1), (r^g-r^w)*q.Zdot x r k g*q.Z x r l w

def block (x r : ℝ) (l h : ℕ) :=
  ∑ g ∈ range (q.n+1), ∑ w ∈ range (q.n+1), if w<g then q.pair x r l h g w else 0

theorem ordered_det (x r : ℝ) (k l : ℕ) :
    q.detRow x r k l + (if k=l then 0 else q.detRow x r l k) =
    ∑ g ∈ range (q.n+1), ∑ w ∈ range (q.n+1), q.ordered x r k l g w := by
  by_cases he : k=l
  · subst k
    simp [ordered,detRow,mul_assoc]
  rw [if_neg he,detRow,detRow,sum_comm (s:=range (q.n+1))
    (f:=fun g w => (r^g-r^w)*q.Zdot x r l g*q.Z x r k w),←sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [ordered,if_neg he]
  ring

theorem block_eq (x r : ℝ) (l h : ℕ) :
    q.detRow x r (l+h) l + (if l+h=l then 0 else q.detRow x r l (l+h)) =
    q.block x r l h := by
  rw [q.ordered_det,triangle_strict q.n _ (fun i => by simp [ordered]),block]
  simp_rw [q.pair_eq]
end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.pair_eq
#print axioms Votes.Caps.Boxes.block_eq

