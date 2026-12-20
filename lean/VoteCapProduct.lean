import VoteCapCovariance

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def capValue (W : Finset A) (h : ℕ) (c : A → ℕ) : ℝ :=
  if W.sup c ≤ h then 1 else 0

def capProb (p : Dist A) (W : Finset A) (n h : ℕ) :=
  avg p (fun x : Sample A n => capValue W h (count x))

omit [Nontrivial A] in
theorem cap_step (p : Dist A) {W : Finset A} (he : e ∉ W) (n h : ℕ) :
    capProb p (insert e W) n h ≤ capProb p W n h *
      avg p (fun x : Sample A n => if count x e ≤ h then (1:ℝ) else 0) := by
  let g := fun i : ℕ => if i ≤ h then (1:ℝ) else 0
  have ha : Antitone (capValue W h) := by
    intro c d hcd
    have hh : W.sup c ≤ W.sup d :=
      Finset.sup_le fun i hi => (hcd i).trans (le_sup hi)
    unfold capValue
    split <;> split <;> first | omega | norm_num
  have hb : Antitone g := by
    intro i j hij
    unfold g
    split <;> split <;> first | omega | norm_num
  have hz (c : A → ℕ) : capValue W h (addCount e 1 c) = capValue W h c := by
    have hv : W.sup (addCount e 1 c) = W.sup c := by
      refine Finset.sup_congr rfl ?_
      intro i hi
      simp [addCount,show e ≠ i from fun hh => he (hh ▸ hi)]
    simp only [capValue,hv]
  have hd (c : A → ℕ) : capValue (insert e W) h c = capValue W h c * g (c e) := by
    simp only [capValue,g,sup_insert,sup_le_iff]
    by_cases h₀ : c e ≤ h <;> by_cases h₁ : W.sup c ≤ h <;> simp [h₀,h₁]
  unfold capProb
  simp_rw [hd]
  exact count_covariance p e n _ _ ha hb hz

theorem no_more (e : A) (n h : ℕ) :
    avg (uniform A) (fun x : Sample A n => if count x e ≤ h then (1:ℝ) else 0) =
      1 - countTail e n h := by
  rw [eq_sub_iff_add_eq]
  change _ + avg (uniform A) (fun x : Sample A n => if h < count x e then (1:ℝ) else 0) = 1
  rw [←add_avg]
  have hh (x : Sample A n) :
      (if count x e ≤ h then (1:ℝ) else 0) + (if h < count x e then 1 else 0) = 1 := by
    split <;> split <;> first | omega | norm_num
  simp only [hh,const_avg]

theorem countTail_same (a b : A) (n h : ℕ) : countTail a n h = countTail b n h := by
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [←mass_above,←mass_above]
  have he : sliceMass a n = sliceMass b n := by
    funext s
    simp only [sliceMass,size_others]
  rw [he]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.cap_step
#print axioms Votes.Phase.Sparse.no_more
#print axioms Votes.Phase.Sparse.countTail_same

