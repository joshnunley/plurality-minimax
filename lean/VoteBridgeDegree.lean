import VoteBridgePacked

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- Polynomials in the number of unit names. Multiplication by x+b
and linear combinations suffice, avoiding a symbolic expansion. -/
inductive Deg : ℕ → (ℝ → ℝ) → Prop where
  | const (a : ℝ) : Deg 0 (fun _ => a)
  | add {d f g} : Deg d f → Deg d g → Deg d (fun x => f x + g x)
  | scale {d f} (a : ℝ) : Deg d f → Deg d (fun x => a * f x)
  | step {d f} (a : ℝ) : Deg d f → Deg (d+1) (fun x => (x+a)*f x)
  | mono {d e f} : Deg d f → d ≤ e → Deg e f

namespace Deg
variable {f g : ℝ → ℝ} {d e : ℕ}

theorem C (a : ℝ) : Deg d (fun _ => a) := (const a).mono (Nat.zero_le _)

theorem X (a : ℝ) : Deg 1 (fun x => x+a) := by
  simpa only [mul_one] using step a (const 1)

theorem sub (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem mul (hf : Deg d f) (hg : Deg e g) :
    Deg (d+e) (fun x => f x * g x) := by
  induction hf with
  | const a => simpa only [zero_add] using hg.scale a
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | scale a _ ih => simpa only [mul_assoc] using ih.scale a
  | @step n f a _ ih =>
    rw [show n+1+e = n+e+1 by omega]
    simpa only [mul_assoc] using ih.step a
  | mono _ h ih => exact ih.mono (Nat.add_le_add_right h _)

theorem pow (hf : Deg 1 f) (k : ℕ) : Deg k (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Deg d (F i)) : Deg d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact C _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem translate (hf : Deg d f) (a : ℝ) : Deg d (fun x => f (x+a)) := by
  induction hf with
  | const b => exact const b
  | add _ _ ih ik => exact ih.add ik
  | scale b _ ih => exact ih.scale b
  | step b _ ih => simpa only [add_assoc] using ih.step (a+b)
  | mono _ h ih => exact ih.mono h

def delta (f : ℝ → ℝ) (x : ℝ) := f (x+1)-f x

theorem lower (hf : Deg d f) :
    (d=0 → ∀ x, delta f x = 0) ∧ (∀ a, d ≤ a+1 → Deg a (delta f)) := by
  induction hf with
  | const b =>
    have he : delta (fun _ => b) = fun _ => 0 := by ext;simp [delta]
    rw [he]
    exact ⟨fun _ _ => rfl, fun _ _ => C 0⟩
  | add _ _ ih ik =>
    have he (f g : ℝ → ℝ) :
        delta (fun x => f x+g x) = fun x => delta f x + delta g x := by
      ext;unfold delta;ring
    rw [he]
    exact ⟨fun h x => by simp only [ih.1 h,ik.1 h,add_zero],
      fun a ha => (ih.2 a ha).add (ik.2 a ha)⟩
  | scale b _ ih =>
    have he (f : ℝ → ℝ) :
        delta (fun x => b*f x) = fun x => b*delta f x := by
      ext;unfold delta;ring
    rw [he]
    exact ⟨fun h x => by simp only [ih.1 h,mul_zero],
      fun a ha => (ih.2 a ha).scale b⟩
  | @step n f b hf ih =>
    refine ⟨by omega,fun a ha => ?_⟩
    have he : delta (fun x => (x+b)*f x) =
        fun x => f (x+1) + (x+b)*delta f x := by ext;unfold delta;ring
    rw [he]
    apply ((hf.translate 1).mono (by omega : n ≤ a)).add
    cases n with
    | zero => simp only [ih.1 rfl,mul_zero];exact C _
    | succ n => exact ((ih.2 n le_rfl).step b).mono (by omega)
  | mono _ h ih => exact ⟨fun h' => ih.1 (by omega),fun a ha => ih.2 a (by omega)⟩

theorem vanishes (hf : Deg d f) :
    ∀ r, difference (fun a => f a) (d+1) r = 0 := by
  have he (f : ℝ → ℝ) (j r : ℕ) : difference (fun a => delta f a) j r =
      difference (fun a => f a) (j+1) r := by
    induction j generalizing r with
    | zero => simp [difference,delta]
    | succ j ih => rw [difference];dsimp only;rw [ih,ih];rfl
  induction d generalizing f with
  | zero =>
    intro r
    rw [←he]
    exact hf.lower.1 rfl _
  | succ d ih =>
    intro r
    rw [←he]
    exact ih (hf.lower.2 d le_rfl) r

end Deg

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.Deg.lower
#print axioms Votes.Phase.Sparse.Deg.vanishes
