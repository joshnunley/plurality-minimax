import VoteRunnerNormal

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- The sufficient tail comparison in terms of the single-count
atom, the winning margin, and the upper tails of one count and the maximum. -/
def TailComparison (e : A) (n h : ℕ) :=
  (size A-2)*countAtom e (n-1) h ≤
    size A * (1-cutoff A n*gapMean A n) * (peakTail A n h - countTail e n h)

theorem crossing_of_compare (e : A) [Nontrivial (others e)] (hn : 2 ≤ n) {h : ℕ}
    (hh : h ≤ n) (ht : TailComparison e n h) : Crossing e n h := by
  unfold Crossing
  dsimp only
  rw [slice_mass_total,mass_above,peak_above e hn]
  let T := size A ^ n
  let U := whole n (rivalMass e n)
  let D := peakTail A n h - countTail e n h
  have hv : 1 < size A := by
    unfold size
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  have hu : 0 < U := rival_count_pos e hn
  have hT : 0 < T := pow_pos (size_pos A) _
  have hx : 0 ≤ U * T * (n:ℝ) * (size A-1) * T := by
    have hy := sub_pos.mpr hv
    positivity
  have he := opponent_excess e (by omega : 0 < n)
  have hf := atom_erase e hh
  apply le_of_mul_le_mul_left _ (size_pos A)
  unfold TailComparison at ht
  have h₁ := mul_le_mul_of_nonneg_left ht hx
  have h₂ := congrArg (fun y : ℝ => (size A-2)*U*T*y) hf
  have h₃ := congrArg (fun y : ℝ => size A*n*U*T*D*y) he
  unfold U T D at *
  linarith only [h₁,h₂,h₃]

theorem compare_suffices (e : A) [Nontrivial (others e)] (hn : 2 ≤ n) {h : ℕ}
    (hh : h ≤ n) (ht : TailComparison e n h) :
    (∑ x : Sample A n, if h < count x e then netPrize e x else 0) ≤ 0 :=
  runner_suffices e hn h (bound_from_crossing hh (crossing_of_compare e hn hh ht))

theorem cutoff_from_comparison (hn : 92 ≤ n)
    (hc : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        3 ≤ Fintype.card B → Fintype.card B ≤ Fintype.card A →
        Adjacent B l ∧ ∀ (e : B) (h : ℕ), l < Fintype.card B*h → 2*h < l →
          TailComparison e l h ∨
          (∑ x : Sample B l, if h < count x e then netPrize e x else 0) ≤ 0) :
    Conclusion A n := by
  apply cutoff_from_counts hn
  intro l t he hs B _ _ _ hm hu
  have h₀ := t_small he hn hs
  obtain ⟨hd,ht⟩ := hc l t he hs B hm hu
  apply count_region (by omega) hm hd
  intro e h hl hh
  have : Nontrivial (others e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
  exact (ht e h hl hh).elim (compare_suffices e (by omega) (by omega)) id

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.crossing_of_compare
#print axioms Votes.Phase.Sparse.compare_suffices
#print axioms Votes.Phase.Sparse.cutoff_from_comparison

