import VoteTailWide

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem ample_test (e : A) [Nontrivial (others e)] (hn : 2 ≤ n)
    {h : ℕ} (hx : x*n ≤ (n:ℝ)-maxMean (uniform A) n)
    (hy : 0 ≤ 1 - countTail e n h - y)
    (hc : (1-countTail e n h)^(Fintype.card A) ≤ x * (1-countTail e n h-y))
    (hf : r*countAtom e (n-1) h ≤ y) : TailTests e n h r := by
  refine Or.inr (hf.trans ?_)
  rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le]
  apply (div_le_iff₀ (coincident_count e hn)).mpr
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hx hy]

theorem wide_middle_test (e : A) [Nontrivial (others e)] (hm : 33 ≤ Fintype.card A)
    (hn : 83 ≤ n) {h : ℕ} (hh : h < n) (hl : n < Fintype.card A * h)
    (ht : 1 ≤ size A * countTail e n h)
    (hf : r*countAtom e (n-1) h ≤ 49/100) : TailTests e n h r := by
  have hx := count_median e hh hl.le
  exact ample_test e (by omega) (y:=49/100) (ample_field hm hn) (by linarith only [hx])
    (wide_middle_numeric hm ht hx) hf

theorem wide_tail_test (e : A) [Nontrivial (others e)] (hm : 33 ≤ Fintype.card A)
    (hn : 83 ≤ n) {h : ℕ} (hh : h < n) (hl : n < Fintype.card A * h)
    (hr : r ≤ 14/5) (hf : r*countAtom e (n-1) h ≤ 49/100) :
    TailTests e n h r ∨ FarAtoms e n h := by
  rcases le_total (size A * countTail e n h) 1 with ht|ht
  · exact wide_small_tail e hm hn hr ht
  exact Or.inl (wide_middle_test e hm hn hh hl ht hf)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.ample_test
#print axioms Votes.Phase.Sparse.wide_tail_test

