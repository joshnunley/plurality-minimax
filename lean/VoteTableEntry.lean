import VoteTableOuter

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

theorem lid_initial (hh : h ≤ k) (t : ℝ) : lid k t h = t^(if h=k then 1 else 0) := by
  rw [lid]
  split_ifs <;> first | omega | simp

omit [Nontrivial A] in
theorem entry_eq {w : A → ℝ} {j : A} (hj : j ∈ rest b a)
    (hw : ∀ i ∈ (rest b a).erase j, w i = 1 ∨ w i = 0)
    (hn : 0 < n) (k h : ℕ) :
    entry w b a n k h = w b^k * w a^h *
      coef n k h (((rest b a).erase j).toList.filter (fun i => decide (w i = 1))).length (w j) := by
  obtain ⟨hja,hjb⟩ := rest_iff.mp hj
  rw [entry,coef]
  split
  · rename_i hc
    obtain ⟨hk,hh,hkh⟩ := hc
    have he : (n:ℤ) - k - h = ((n-k-h:ℕ):ℤ) := by omega
    simp_rw [he,ways_perm w k _ (split_rest hjb hja.symm),←kernel_ways,lid_initial hh]
    rw [outer_eq j hk (fun i hi => hw i (mem_toList.mp hi)),atom_nat,atom_nat]
    ring
  have hz (t : ℝ) : lid k t h * ways w (rest b a).toList k t ((n:ℤ)-k-h) = 0 := by
    by_cases hh : k < h
    · rw [lid,if_neg (by omega),if_neg (by omega),zero_mul]
    by_cases hkh : n < k+h
    · rw [ways_neg _ _ _ _ (by omega),mul_zero]
    have hzero : k = 0 := by omega
    subst k
    rw [ways_cap_zero _ _ _ (by omega),mul_zero]
  simp_rw [hz]
  simp [avg]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.entry_eq

