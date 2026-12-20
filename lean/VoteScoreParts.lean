import VoteValueMono
import VoteIncumbentTest

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {x z y r : ℝ}

def highFn (k g : ℕ) := if g=0 then twoT (q.F k 0) else oneT (q.F k g)
def lowFn (k g : ℕ) := if g=0 then twoB (q.F k 1) else oneB (q.F k (g+1))

def part (k : ℕ) (x z : ℝ) (g : ℕ) (t : ℝ) :=
  z^g * fall k g * (q.highFn k g t + k/x * q.lowFn k g t)

theorem high_cont (k g : ℕ) : Continuous (q.highFn k g) := by
  rw [highFn];split
  · exact (q.poly _ _).ctt
  exact (q.poly _ _).ct

theorem low_cont (k g : ℕ) : Continuous (q.lowFn k g) := by
  rw [lowFn];split
  · exact (q.poly _ _).ctb
  exact (q.poly _ _).cb

theorem part_cont (k : ℕ) (x z : ℝ) (g : ℕ) : Continuous (q.part k x z g) :=
  continuous_const.mul ((q.high_cont k g).add (continuous_const.mul (q.low_cont k g)))

theorem part_avg (k : ℕ) (x z : ℝ) (g : ℕ) :
    avg (q.part k x z g) = z^g * fall k g * (q.hit k g + k/x * q.join k g) := by
  unfold part
  have hc : Continuous (fun t => k/x * q.lowFn k g t) := continuous_const.mul (q.low_cont k g)
  rw [avg_left,avg_add (q.high_cont k g) hc,avg_left]
  by_cases h : g=0 <;> simp only [highFn,lowFn,hit,join,h,↓reduceIte] <;> rfl

theorem combo_parts {k : ℕ} (hk : k < q.n+1) (x z t : ℝ) :
    combo k t (residuals q.p q.S q.n k t) x⁻¹ z =
    ∑ g ∈ range (q.n+1), q.part k x z g t := by
  rw [combo,scan_long hk,scan_long hk]
  simp only [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : g = 0
  · subst g
    simp only [highFn,lowFn,part,flat,↓reduceIte,fall_zero,twoT,twoB,F,Nat.cast_zero,
      Nat.cast_one,zero_add]
    ring
  simp only [highFn,lowFn,part,flat,if_neg h,oneT,oneB,F,Nat.cast_add,Nat.cast_one,add_zero]
  ring

theorem score_parts {j : A} (hj : 0 < q.p j) {k : ℕ} (hk : k < q.n+1)
    (hy : y * q.p j = r⁻¹) (x : ℝ) :
    y^k * scoreC q.p (j::q.S) q.n x k =
      ∑ g ∈ range (q.n+1), (q.p j)⁻¹^g * q.Z x r k g := by
  have he : y^k * common k x (q.p j) = row x r k := by
    unfold common row ff
    rw [div_eq_mul_inv x r,←hy,mul_pow,mul_pow]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  have hv : scoreRow q.p (j::q.S) q.n x k =
      fun t => common k x (q.p j) * ∑ g ∈ range (q.n+1), q.part k x (q.p j)⁻¹ g t := by
    funext t
    rw [score_combo _ _ _ hj,q.combo_parts hk]
  rw [scoreC,hv,avg_left,←mul_assoc,he,avg_sum _ (q.part k x (q.p j)⁻¹)
    (fun g _ => q.part_cont _ _ _ _),mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [part_avg,Z];ring

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.score_parts

