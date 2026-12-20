import VoteTieEmbed

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- The only exceptional weight may be zero. -/
def OneWeak (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (p : Dist A) (a b e : A), Profile p a b → e ≠ a → e ≠ b →
    (∀ j, j ≠ e → p.val j = p.val b) →
      p.val b ≤ cutoff A n * Force.score p a b n 0

theorem ordinary_uniform (hn : 0 < n) (hab : a ≠ b) :
    cutoff A n * Force.score (uniform A) a b n 0 = u A := by
  let s := fun _ : Fin n => false
  have h := Force.flat_prize (p:=uniform A) (a:=a) (b:=b) hn (fun _ _ => rfl) rfl hab s
  have ht : times s = 0 := by simp [s,times]
  rw [ht,zero_mul,sub_zero,sub_zero] at h
  change (1-u A) * gain (uniform A) a s b = u A * slope A n at h
  rw [cutoff,score_zero,div_mul_eq_mul_div,div_eq_iff (slope_pos hn).ne']
  exact h

abbrev others (e : A) := {j : A // j ≠ e}

def includeOthers (e : A) : others e ↪ A := ⟨Subtype.val,Subtype.val_injective⟩

omit [Nontrivial A] in
theorem card_others (e : A) : Fintype.card (others e) = Fintype.card A - 1 := by
  change Fintype.card {j : A // ¬ j=e} = _
  rw [Fintype.card_subtype_compl (fun j => j=e)]
  simp

theorem adjacent_price (hn : 0 < n) (ht : OneWeak A n) (e : A) [Nontrivial (others e)] :
    cutoff (others e) n ≤ cutoff A n := by
  let f := includeOthers e
  obtain ⟨a,b,hab⟩ := exists_pair_ne (others e)
  have hp := (uniform_lift f hab).1
  have h := ht _ _ _ e hp a.property.symm b.property.symm (by
    intro j hj
    rw [lift_inside f _ b]
    exact lift_inside f _ ⟨j,hj⟩)
  rw [lift_inside,lift_ordinary f hn] at h
  have hz : 0 < Force.score (uniform (others e)) a b n 0 := by
    apply pos_of_mul_pos_right _ (cutoff_pos (A:=others e) hn).le
    rw [ordinary_uniform hn hab]
    exact u_pos _
  apply le_of_mul_le_mul_right _ hz
  rw [ordinary_uniform hn hab]
  exact h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.ordinary_uniform
#print axioms Votes.Phase.Sparse.adjacent_price

