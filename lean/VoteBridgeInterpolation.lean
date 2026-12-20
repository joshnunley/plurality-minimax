import VoteBridgePolynomial

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

namespace Deg
variable {f g : ℝ → ℝ} {d : ℕ}

/-- Deflate by one known zero, using only the operations in Deg. -/
theorem factor (hf : Deg d f) (a : ℝ) :
    ∃ g, Deg (d-1) g ∧ ∀ x, f x - f a = (x-a)*g x := by
  induction hf with
  | const c => exact ⟨fun _ => 0,C _,fun x => by ring⟩
  | add _ _ ih ik =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨h,hh,hf⟩ := ik
    exact ⟨_,hg.add hh,fun x => by dsimp only;rw [mul_add,←he,←hf];ring⟩
  | scale b _ ih =>
    obtain ⟨g,hg,he⟩ := ih
    exact ⟨_,hg.scale b,fun x => by dsimp only;rw [mul_left_comm,←he];ring⟩
  | @step k f b hf ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,hf.add ((hg.scale (a+b)).mono (by omega)),fun x => ?_⟩
    dsimp only
    rw [mul_add,mul_left_comm (x-a),←he]
    ring
  | mono _ h ih =>
    obtain ⟨g,hg,he⟩ := ih
    exact ⟨g,hg.mono (by omega),he⟩

theorem on_grid (hf : Deg d f) (a : ℕ)
    (h : ∀ j : ℕ, j ≤ d → f (a+j:ℕ) = 0) : ∀ x, f x = 0 := by
  induction d generalizing a f with
  | zero =>
    have hconst : ∀ {k : ℕ} {g : ℝ → ℝ}, Deg k g → k=0 → ∀ x y, g x = g y := by
      intro k g hg
      induction hg with
      | const => exact fun _ _ _ => rfl
      | add _ _ ih ik => exact fun hk x y => congrArg₂ (· + ·) (ih hk x y) (ik hk x y)
      | scale b _ ih => exact fun hk x y => congrArg (b * ·) (ih hk x y)
      | step => omega
      | mono _ _ ih => exact fun _ => ih (by omega)
    intro x
    exact (hconst hf rfl x _).trans (h 0 le_rfl)
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := hf.factor a
    have ha : f a = 0 := by simpa using h 0 (by omega)
    have hz : ∀ x, g x = 0 := by
      apply ih hg (a+1)
      intro j hj
      have h₁ := he (↑(a+1+j:ℕ))
      have h₂ : f ↑(a+1+j:ℕ) = 0 := by
        rw [show a+1+j = a+(j+1) by omega];exact h _ (by omega)
      rw [ha,h₂,sub_zero] at h₁
      exact (mul_eq_zero.mp h₁.symm).resolve_left (sub_ne_zero.mpr
        (by exact_mod_cast (show a+1+j ≠ a by omega)))
    intro x
    simpa only [ha,hz,mul_zero,sub_zero] using he x

theorem grid_eq (hf : Deg d f) (hg : Deg d g)
    (h : ∀ j : ℕ, j ≤ d → f j = g j) : ∀ x, f x = g x := by
  have ht := (hf.sub hg).on_grid 0 (fun j hj => by simp [h j hj])
  exact fun x => sub_eq_zero.mp (ht x)

theorem right (hf : Deg d f) (a : ℝ) : Deg d (fun r => f r * a) := by
  simpa only [mul_comm a] using hf.scale a

theorem id : Deg 1 (fun x => x) := by simpa using X 0

end Deg

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.Deg.factor
#print axioms Votes.Phase.Sparse.Deg.on_grid
#print axioms Votes.Phase.Sparse.Deg.grid_eq
