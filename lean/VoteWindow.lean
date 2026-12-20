import VoteLostSmall

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- The only forced counts for which the unforced comparison does not
yet suffice. The thin share is at most one third. -/
def Window (p : Dist A) (b : A) (n l t : ℕ) :=
  1-residualMass p b < (t:ℝ)*cutoff A l ∧
    (n:ℝ)*cutoff A n*t < (l:ℝ) ∧ t^2 < l ∧ 0 < t

theorem window_or (hp : Profile p a b) (hl : 0 < l) (hn : l ≤ n)
    (hd : 1 ≤ cutoff A l * change (P A l) p (move b a) b) :
    Window p b n l t ∨ Enough p a b n l t := by
  by_cases h : t * cutoff A l ≤ 1-residualMass p b
  · exact Or.inr (lost_small hp hl hn h hd)
  by_cases ht : (l:ℝ) ≤ n*cutoff A n*t
  · exact Or.inr (forced_large hp hl hn ht)
  refine Or.inl ⟨lt_of_not_ge h,lt_of_not_ge ht,lt_of_not_ge (fun hs =>
    ht (large_block A hl hn hs)),?_⟩
  by_contra! hv
  have he : t = 0 := by omega
  rw [he,Nat.cast_zero,zero_mul] at h
  linarith only [h,(residual_bounds hp).2]

theorem window_reduction (hn : 9 ≤ n)
    (h : 3 ≤ Fintype.card A → 9 ≤ n →
      ∀ (p : Dist A) (a b : A), Profile p a b →
        ∀ l t : ℕ, n = l+t → 5 ≤ l → t^2 < l →
          (1 ≤ cutoff A l * change (P A l) p (move b a) b) ∧
          (Window p b n l t → Enough p a b n l t)) :
    Conclusion A n := by
  apply cutoff_from_reduced (by omega)
  intro hm _ p a b hp s
  obtain ⟨l,t,he,hs,hb,hg⟩ := block hp s
  rw [hs,hb,hg,show (n:ℝ)-t = l by rw [he,Nat.cast_add,add_sub_cancel_right]]
  have hn' : l ≤ n := by omega
  by_cases ht : l < t
  · rw [automatic p hp.1 ht,mul_zero,←hg]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cutoff_pos (by omega)).le) (gain_positive hp _)
  have hl : 5 ≤ l := by omega
  by_cases hu : l ≤ t^2
  · exact forced_large hp (by omega) hn' (large_block A (by omega) hn' hu)
  obtain ⟨hd,hc⟩ := h hm (by omega) p a b hp l t he hl (lt_of_not_ge hu)
  exact (window_or (t:=t) hp (by omega) hn' hd).elim hc id

theorem window_of_odds (hp : Profile p a b) (hl : 0 < l) (hn : l ≤ n)
    (hd : 1 ≤ cutoff A l * change (P A l) p (move b a) b) (ho : Odds p a b l t) :
    Enough p a b n l t := by
  have h₀ := scale_tie hp hl hn hd
  rw [←score_zero,mul_comm (l:ℝ)] at h₀
  refine (mul_le_mul_of_nonneg_right h₀ (compare_nn p a b l t)).trans ?_
  rw [mul_assoc _ (Force.score p a b l 0)]
  exact mul_le_mul_of_nonneg_left (score_odds hp ho)
    (mul_nonneg (Nat.cast_nonneg _) (cutoff_pos (hl.trans_le hn)).le)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.window_or
#print axioms Votes.Phase.Sparse.window_reduction
#print axioms Votes.Phase.Sparse.window_of_odds

