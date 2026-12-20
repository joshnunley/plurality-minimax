import VoteCapDominance

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def FarAtoms (e : A) [Nontrivial (others e)] (n h : ℕ) :=
  ∃ i : others e, ∀ s : ℕ, h < s → s ≤ n →
    (n:ℝ)*cutoff A n * countAtom i (n-s-1) (s-1) ≤ 1

theorem far_slice (e : A) [Nontrivial (others e)] {h s : ℕ}
    (hl : n < Fintype.card A*h) (hs : h < s) (hn : s ≤ n) (hf : FarAtoms e n h) :
    sliceNet e n s ≤ 0 := by
  obtain ⟨i,hi⟩ := hf
  have he := hi s hs hn
  rw [←net_split e s hn]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases s with
  | zero => omega
  | succ s =>
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at he
    have hm : Fintype.card A = Fintype.card (others e)+1 := by
      have h₁ := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨e⟩)
      rw [card_others];omega
    have hx := hl.trans_le (Nat.mul_le_mul_left _ hs.le)
    rw [hm,Nat.add_mul,one_mul] at hx
    rw [net_slice]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (far_block e i (by omega) he)

theorem far_tail (e : A) [Nontrivial (others e)] {h : ℕ}
    (hl : n < Fintype.card A*h) (hf : FarAtoms e n h) :
    (∑ x : Sample A n, if h < count x e then netPrize e x else 0) ≤ 0 := by
  rw [net_tail_eq]
  refine sum_nonpos fun s hs => ?_
  obtain ⟨hr,hh⟩ := mem_filter.mp hs
  exact far_slice e hl hh (Nat.le_of_lt_succ (mem_range.mp hr)) hf

def FieldTests (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  Adjacent A n ∧ ∃ α : ℝ, 0 ≤ α ∧ MarginBound A n α ∧
    ∀ (e : A) [Nontrivial (others e)] (h : ℕ), n < Fintype.card A*h → 2*h < n →
      TailTests e n h α ∨ FarAtoms e n h

theorem cutoff_from_field_tests (hn : 92 ≤ n)
    (hc : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        3 ≤ Fintype.card B → Fintype.card B ≤ Fintype.card A → FieldTests B l) :
    Conclusion A n := by
  apply cutoff_from_tail_tests hn
  intro l t he hs B _ _ _ hm hu
  obtain ⟨hd,α,hr,hα,ht⟩ := hc l t he hs B hm hu
  refine ⟨hd,α,hr,hα,fun e h hl hh => ?_⟩
  have : Nontrivial (others e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
  exact (ht e h hl hh).imp_right (far_tail e hl)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.far_tail
#print axioms Votes.Phase.Sparse.cutoff_from_field_tests

