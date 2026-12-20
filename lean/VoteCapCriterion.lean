import VoteCapSmall

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def MarginBound (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) (α : ℝ) :=
  size A - 2 ≤ α * (size A * (1-cutoff A n * gapMean A n))

def TailTests (e : A) (n h : ℕ) (α : ℝ) :=
  (size A * countTail e n h ≤ 1 ∧
    2*(1+α)*countAtom e (n-1) h ≤ (size A-1)*countTail e n h) ∨
  α * countAtom e (n-1) h ≤
    1-countTail e n h - (n:ℝ)*(1-countTail e n h)^Fintype.card A/(n-maxMean (uniform A) n)

theorem tail_from_tests (e : A) [Nontrivial (others e)] (hn : 2 ≤ n) {h : ℕ}
    (hh : h < n) (hl : n < Fintype.card A*h) (hr : 0 ≤ r)
    (hm : MarginBound A n r) (ht : TailTests e n h r) : TailComparison e n h := by
  have hf : 0 ≤ countAtom e (n-1) h :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (by dsimp only; split <;> norm_num)
  have hu : r * countAtom e (n-1) h ≤ peakTail A n h - countTail e n h := by
    rcases ht with ⟨hs,hc⟩|hc
    · exact small_tail e hn hh hl hs (mul_nonneg hr hf) (by linarith only [hc])
    linarith only [hc,peak_tail_lower e hn h]
  have hp := mul_nonneg (size_pos A).le (sub_nonneg.mpr (gap_discount (by omega : 0 < n) e))
  unfold TailComparison
  exact (mul_le_mul_of_nonneg_right hm hf).trans (by
    rw [mul_comm r, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hp)

theorem cutoff_from_tail_tests (hn : 92 ≤ n)
    (hc : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        3 ≤ Fintype.card B → Fintype.card B ≤ Fintype.card A →
        Adjacent B l ∧ ∃ α : ℝ, 0 ≤ α ∧ MarginBound B l α ∧
          ∀ (e : B) (h : ℕ), l < Fintype.card B*h → 2*h < l →
          TailTests e l h α ∨
          (∑ x : Sample B l, if h < count x e then netPrize e x else 0) ≤ 0) :
    Conclusion A n := by
  apply cutoff_from_comparison hn
  intro l t he hs B _ _ _ hm hu
  obtain ⟨hd,α,hr,hα,ht⟩ := hc l t he hs B hm hu
  refine ⟨hd,fun e h hl hh => ?_⟩
  have : Nontrivial (others e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
  have h₀ := t_small he hn hs
  exact (ht e h hl hh).imp_left (tail_from_tests e (by omega) (by omega) hl hr hα)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.tail_from_tests
#print axioms Votes.Phase.Sparse.cutoff_from_tail_tests

