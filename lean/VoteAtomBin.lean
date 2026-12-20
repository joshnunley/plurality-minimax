import VoteAtomRegular

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def BinCheck (p : Dist A) (a b : A) (n l : ℕ) :=
  let D := (n:ℝ) * cutoff A n / l
  ∀ j, j ≤ l → (D + 2*residualMass p b)*bernoulliAtom l (p.val a) j ≤
    D*(1-residualMass p b-p.val a)

theorem bin_spread (hp : Profile p a b) (hn : 0 < n) (hl : 0 < l)
    (h : BinCheck p a b n l) : Spread p a b n l := by
  let D := (n:ℝ)*cutoff A n/l
  have hd : 0 < D :=
    div_pos (mul_pos (Nat.cast_pos.mpr hn) (cutoff_pos hn)) (Nat.cast_pos.mpr hl)
  have hy : 0 < D+2*residualMass p b :=
    add_pos_of_pos_of_nonneg hd (mul_nonneg (by norm_num) (residual_bounds hp).1)
  have he := div_pos hd hy
  refine cap_scaled hp he (live_cap hp hl he ?_) ?_
  · intro j hj
    rw [div_mul_eq_mul_div,le_div_iff₀ hy,mul_comm]
    exact h j hj
  change _ ≤ D * _
  field_simp
  exact le_of_eq (by ring)

theorem cutoff_from_binomial (hn : 9 ≤ n)
    (ht : 3 ≤ Fintype.card A → 9 ≤ n → ∀ (p : Dist A) (a b : A), Profile p a b →
      NeedTie p a b n ∧
      (¬Budget p b n → ∀ l t, n = l+t → 5 ≤ l → Window p b n l t →
        Spread p a b n l ∨ BinCheck p a b n l)) : Conclusion A n := by
  apply cutoff_from_spread (by omega)
  intro hm hv p a b hp
  obtain ⟨hh,hc⟩ := ht hm hv p a b hp
  exact ⟨hh,fun hb l t he hl hw =>
    (hc hb l t he hl hw).elim id (bin_spread hp (by omega) (by omega))⟩

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.bin_spread
#print axioms Votes.Phase.Sparse.cutoff_from_binomial

