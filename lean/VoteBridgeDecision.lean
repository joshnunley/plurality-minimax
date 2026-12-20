import VoteSelectionShortfall
import VoteBelow

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

variable {d : ℝ} {R : Rule A n}

/-- The benchmark hypothesis in Proposition 3 is sufficient on its own. -/
theorem response_and_count (hn : 0 < n) (hd : 0 < d) (hb : Bounds R d (bench A d)) :
    (∀ i, law R (uniform A).val i = u A) ∧
    (∀ v : A → ℝ, ∑ i, v i = 0 → ∀ i,
      HasDerivAt (fun t => law R (shift (uniform A) v t) i) (v i / d) 0) ∧
    unifMean (selected R) = n*u A + (1-u A)/d ∧ cutoff A n ≤ d := by
  refine ⟨benchmark_share hd hb,?_,?_,cutoff_lower hn hd.le hb⟩
  · intro v hv i
    rw [←benchmark_response hd hb v hv i]
    exact law_deriv R (uniform A) v i
  have h := necessary hb
  rw [advantage] at h
  rw [←sub_eq_iff_eq_add',eq_div_iff hd.ne',mul_comm]
  exact h

/-- Count-based anonymity on the ordered sample space. -/
def Anonymous (R : Rule A n) := ∀ x y : Sample A n,
  (∀ i, count x i = count y i) → ∀ i, (R x).val i = (R y).val i

def Neutral (R : Rule A n) := ∀ (π : Equiv.Perm A) (x : Sample A n) (i : A),
  (R (label π x)).val (π i) = (R x).val i

theorem uniform_ties (ht : top R) (ha : Anonymous R) (he : Neutral R)
    (x : Sample A n) (i : A) : (R x).val i = (plurality x).val i := by
  by_cases hi : i ∈ winners x
  · have same (j : A) (hj : j ∈ winners x) : (R x).val j = (R x).val i := by
      have heq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      let π := Equiv.swap i j
      have h : ∀ k, count (label π x) k = count x k := by
        intro k
        obtain ⟨a,rfl⟩ := π.surjective k
        rw [count_label]
        by_cases hu : a = i
        · subst a;simpa [π] using heq
        by_cases hv : a = j
        · subst a;simpa [π] using heq.symm
        rw [Equiv.swap_apply_of_ne_of_ne hu hv]
      have h₁ := (ha _ _ h (π i)).symm.trans (he π x i)
      simpa [π] using h₁
    have ht' : ∑ j ∈ winners x, (R x).val j = 1 := by
      rw [←(R x).total]
      exact sum_subset (subset_univ _) fun j hj hj' =>
        by_contra fun h => hj' (mem_filter.mpr ⟨hj,ht x j h⟩)
    rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at ht'
    simp only [plurality,if_pos hi]
    exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans ht')
  have h : (R x).val i = 0 := by
    by_contra hh
    exact hi (mem_filter.mpr ⟨mem_univ _,ht x i hh⟩)
  simp [plurality,h,hi]

theorem optimal_bounds (hc : Conclusion A n) (hd : cutoff A n ≤ d)
    (hr : Minimax R d) : Bounds R d (bench A d) := by
  obtain ⟨_,_,hb,_⟩ := hc.1.above d hd
  exact hr _ _ hb

theorem minimax_iff (hc : Conclusion A n) (hd : 0 ≤ d) :
    Minimax (P A n) d ↔ d ≤ cutoff A n := by
  refine ⟨fun hr => ?_,hc.1.minimax d hd⟩
  by_contra! h
  exact hc.1.strict d h (optimal_bounds hc h.le hr)

theorem value_iff (hc : Conclusion A n) (hd : 0 ≤ d) :
    Value A n d (bench A d) ↔ cutoff A n ≤ d := by
  constructor
  · rintro ⟨⟨R,h⟩,_⟩
    exact le_of_not_gt fun hu => hc.1.below d hd hu R h
  intro hu
  obtain ⟨_,_,hb,_⟩ := hc.1.above d hu
  exact ⟨⟨_,hb⟩,fun _ _ h => benchmark h⟩

theorem strict_value (hn : 0 < n) (hd : 0 ≤ d) (hu : d < cutoff A n) :
    ∃ v, Value A n d v ∧ bench A d < v := by
  obtain ⟨hr,_,g,hg,hl⟩ := Phase.below hn hd hu
  obtain ⟨p,i,hw⟩ := worst_exists (P A n) d
  exact ⟨_,⟨⟨P A n,hw⟩,fun _ _ h => hr _ _ h p i⟩,hg.trans_le (hl _ _ hw)⟩

theorem optimal_at_cutoff (hc : Conclusion A n) (hr : Minimax R (cutoff A n))
    (ha : Anonymous R) (he : Neutral R) (x : Sample A n) (i : A) :
    (R x).val i = (plurality x).val i :=
  uniform_ties (hc.1.rigid R (optimal_bounds hc le_rfl hr)) ha he x i

theorem optimal_above (hn : 0 < n) (hc : Conclusion A n) (hd : cutoff A n < d)
    (hr : Minimax R d) :
    0 < (1-u A)*(1/(cutoff A n)-1/d)/n ∧
    (1-u A)*(1/(cutoff A n)-1/d)/n ≤ unifMean (misses R) := by
  have hp := cutoff_pos (A:=A) hn
  exact ⟨div_pos (mul_pos (sub_pos.mpr (u_lt_one A))
    (sub_pos.mpr (one_div_lt_one_div_of_lt hp hd))) (by positivity),
    probability_lower hn (hp.trans hd) (optimal_bounds hc hd.le hr)⟩

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.response_and_count
#print axioms Votes.Phase.Sparse.uniform_ties
#print axioms Votes.Phase.Sparse.optimal_bounds
#print axioms Votes.Phase.Sparse.minimax_iff
#print axioms Votes.Phase.Sparse.value_iff
#print axioms Votes.Phase.Sparse.strict_value
#print axioms Votes.Phase.Sparse.optimal_at_cutoff
#print axioms Votes.Phase.Sparse.optimal_above
