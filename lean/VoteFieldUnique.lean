import VoteFieldMark

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def loneScore (x : Sample A n) : ℝ :=
  if (winners x).card = 1 then peak x else 0

theorem lone_word (x : Sample A n) :
    (∑ i, (count x i:ℝ) * (if oppMax i (count x) < peak x then (1:ℝ) else 0)) =
    loneScore x := by
  simp_rw [gap_unique]
  by_cases hw : (winners x).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp hw
    have hc : count x i = peak x := (mem_filter.mp
      (show i ∈ winners x by rw [hi];simp)).2
    simp [hi,loneScore,hc]
  have hh (i : A) : winners x ≠ {i} := fun h => hw (h ▸ card_singleton _)
  simp [hh,hw,loneScore]

theorem new_lone (x : Sample A n) (i : A) :
    oppMax i (count (addVote i x)) < peak (addVote i x) ↔ count x i = peak x := by
  rw [opp_add_same,peak_add_exact]
  have ho := opp_le i x
  by_cases hi : count x i = peak x
  · rw [if_pos hi]
    omega
  obtain ⟨j,hj⟩ := has_winner x
  have he := (mem_filter.mp hj).2
  have hh : count x j ≤ oppMax i (count x) :=
    le_sup (mem_erase.mpr ⟨fun h => hi (h ▸ he),mem_univ _⟩)
  rw [if_neg hi]
  omega

theorem lone_identity (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    unifMean (fun x : Sample A (n+1) => loneScore x) =
     ↑(n+1) * u A * (1 + extraLeaders A n) := by
  have h := leader_mark n (fun (i : A) c => if oppMax i c < univ.sup c then 1 else 0)
  have hp {l : ℕ} (x : Sample A l) : univ.sup (count x) = peak x := rfl
  simp only [hp,lone_word,new_lone,sum_boole] at h
  rw [extraLeaders,add_sub_cancel]
  exact h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.lone_word
#print axioms Votes.Phase.Sparse.new_lone
#print axioms Votes.Phase.Sparse.lone_identity

