import VoteMixture

open Finset Function
noncomputable section
namespace Votes.Caps

inductive PolyNN : (ℝ → ℝ) → Prop where
  | mono {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : PolyNN (fun t => a*t^n)
  | add {f g : ℝ → ℝ} (hf : PolyNN f) (hg : PolyNN g) : PolyNN (fun t => f t + g t)

namespace PolyNN
variable {f g : ℝ → ℝ}

theorem const {a : ℝ} (ha : 0 ≤ a) : PolyNN (fun _ => a) := by
  simpa using mono ha 0

theorem cont (h : PolyNN f) : Continuous f := by
  induction h with
  | mono _ n => exact continuous_const.mul (continuous_id.pow n)
  | add _ _ ih jh => exact ih.add jh

theorem nn (h : PolyNN f) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  induction h with
  | mono ha n => exact mul_nonneg ha (pow_nonneg ht n)
  | add _ _ ih jh => exact add_nonneg ih jh

theorem mul_mono {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (h : PolyNN f) :
    PolyNN (fun t => a*t^n * f t) := by
  induction h with
  | @mono b hb m =>
    have he : (fun t : ℝ => a*t^n * (b*t^m)) = fun t => (a*b)*t^(n+m) := by
      funext t;rw [pow_add];ring
    rw [he];exact mono (mul_nonneg ha hb) _
  | add _ _ ih jh =>
    simp only [mul_add]
    exact add ih jh

theorem mul (hf : PolyNN f) (hg : PolyNN g) : PolyNN (fun t => f t * g t) := by
  induction hf with
  | mono ha n => exact mul_mono ha n hg
  | add _ _ ih jh =>
    simp only [add_mul]
    exact add ih jh

theorem sum {B : Type} {F : B → ℝ → ℝ} (S : Finset B) (h : ∀ i ∈ S, PolyNN (F i)) :
    PolyNN (fun t => ∑ i ∈ S, F i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact const le_rfl
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact add (h _ (mem_insert_self _ _)) (ih (fun i hi => h _ (mem_insert_of_mem hi)))

theorem box_poly {p : ℝ} (hp : 0 ≤ p) (k : ℕ) (i : ℤ) :
    PolyNN (fun t => box p k t i) := by
  unfold box lid
  split_ifs
  · simpa only [mul_one] using const (atom_nn hp i)
  · simpa using mono (atom_nn hp i) 1
  · simp only [mul_zero];exact const le_rfl

theorem ways_poly {A : Type} {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (S : List A) (k : ℕ) (x : ℤ) :
    PolyNN (fun t => ways p S k t x) := by
  induction S generalizing x with
  | nil => exact const (unit_good.nn x)
  | cons a S ih =>
    change PolyNN (fun t => conv (box (p a) k t) (ways p S k t) x)
    simp only [conv_eq (box_support _ _ _)]
    refine sum (F:=fun i t => box (p a) k t i * ways p S k t (x-i)) _ ?_
    exact fun i _ => (box_poly (hp _) _ i).mul (ih (x-i))
end PolyNN

end Votes.Caps
#print axioms Votes.Caps.PolyNN.ways_poly

