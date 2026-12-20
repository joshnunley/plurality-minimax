import VoteTieLowSum

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem net_zero (hn : 0 < n) (e : A) [Nontrivial (others e)] :
    ∑ x : Sample A n, netPrize e x = 0 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne (others e)
  have hs := prize_identity (a:=(i:A)) (b:=(j:A)) (fun h => hij (Subtype.ext h))
    i.property.symm j.property.symm n (fun _ => 1)
  simp only [one_mul,all_tie_words hn (show (i:A) ≠ (j:A) from fun h => hij (Subtype.ext h)),
    mul_zero] at hs
  exact hs.symm

theorem net_low_prefix (hn : 0 < n) (e : A) [Nontrivial (others e)]
    (hd : cutoff (others e) n ≤ cutoff A n) {h : ℕ} (hh : Fintype.card A * h ≤ n) :
    0 ≤ ∑ x : Sample A n, if count x e ≤ h then netPrize e x else 0 := by
  have ht := sum_nonneg (s:=range (h+1)) (fun s hs =>
    low_slice e (s:=s) hn ((Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hs))).trans hh) hd)
  rw [sum_comm] at ht
  simpa only [sum_ite_eq,mem_range,Nat.lt_succ_iff] using ht

/-- A tail bound is only needed for integer thresholds strictly
between the uniform mean and half the entire sample. -/
def UpperTail (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (e : A) (h : ℕ), n < Fintype.card A * h → 2*h < n →
    (∑ x : Sample A n, if h < count x e then netPrize e x else 0) ≤ 0

def Adjacent (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (e : A) [Nontrivial (others e)], cutoff (others e) n ≤ cutoff A n

theorem count_region (hn : 0 < n) (hm : 3 ≤ Fintype.card A)
    (hd : Adjacent A n) (ht : UpperTail A n) : CountTest A n := by
  apply prefix_from_tails hn hm
  intro e h hh
  by_cases hl : n < Fintype.card A * h
  · exact ht e h hl hh
  have : Nontrivial (others e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
  have he : (∑ x : Sample A n, if count x e ≤ h then netPrize e x else 0) +
      (∑ x : Sample A n, if h < count x e then netPrize e x else 0) = 0 := by
    rw [←sum_add_distrib]
    refine Eq.trans ?_ (net_zero hn e)
    refine sum_congr rfl fun x _ => ?_
    split <;> split <;> first | omega | simp
  linarith only [he,net_low_prefix hn e (hd e) (le_of_not_gt hl)]

theorem cutoff_from_region (hn : 92 ≤ n)
    (ht : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        3 ≤ Fintype.card B → Fintype.card B ≤ Fintype.card A → Adjacent B l ∧ UpperTail B l) :
    Conclusion A n := by
  apply cutoff_from_counts hn
  intro l t he hs B _ _ _ hl hu
  obtain ⟨hd,hp⟩ := ht l t he hs B hl hu
  exact count_region (by omega) hl hd hp

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.net_low_prefix
#print axioms Votes.Phase.Sparse.count_region
#print axioms Votes.Phase.Sparse.cutoff_from_region

