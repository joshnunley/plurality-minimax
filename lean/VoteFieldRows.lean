import VoteFieldPin

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Votes.Caps


def scoreSlice (e : A) (f : Sample A n → ℝ) (h : ℕ) :=
  unifMean (fun x => pin h (count x e) * f x)

def heightWin (e : A) (n h : ℕ) :=
  scoreSlice e (fun x : Sample A n => (plurality x).val e) h

theorem height_winner (e : A) (n h : ℕ) :
    heightWin e n h = heightFactor e n h * Caps.avg (heightWays e n h h) := by
  let v := fun (x : Sample A n) (r : ℝ) =>
    mass (uniform A).val x * (pin h (count x e) * priority x e r)
  have hv : ∀ x ∈ (univ : Finset (Sample A n)), Continuous (v x) :=
    fun x _ => continuous_const.mul (continuous_const.mul (priority_cont x e))
  have h₁ (x : Sample A n) :
      mass (uniform A).val x * (pin h (count x e) * (plurality x).val e) =
      Caps.avg (v x) := by
    unfold v
    rw [plurality_avg,avg_left,avg_left]
  have h₂ (r : ℝ) (x : Sample A n) : v x r =
      mass (uniform A).val x * heightWord e h h r x := by
    unfold v priority heightWord
    by_cases hx : count x e = h
    · rw [hx]
    simp [pin,hx]
  unfold heightWin scoreSlice unifMean
  simp_rw [h₁]
  rw [←avg_sum univ v hv,←avg_left]
  apply congrArg Caps.avg
  funext r
  simp_rw [h₂]
  exact height_pin e n h h r

def marginEvent (e : A) (d : ℕ) (x : Sample A n) : ℝ :=
  if oppMax e (count x) + d < count x e then 1 else 0

def heightClear (e : A) (n d h : ℕ) :=
  scoreSlice e (fun x : Sample A n => marginEvent e d x) h

omit [Nontrivial A] in
theorem lid_all (x : Sample A n) (e : A) (k : ℕ) :
    (∏ a ∈ univ.erase e, lid k 1 (count x a)) =
    if oppMax e (count x) ≤ k then 1 else 0 := by
  split
  · next h =>
    refine prod_eq_one fun a ha => ?_
    have hh : count x a ≤ k := le_trans (le_sup ha) h
    simp only [lid]
    split_ifs <;> first | rfl | omega
  next h =>
    rw [oppMax,Finset.sup_le_iff] at h
    push Not at h
    obtain ⟨a,ha,hk⟩ := h
    refine prod_eq_zero ha ?_
    simp only [lid]
    split_ifs <;> first | rfl | omega

theorem height_clear (e : A) (n d h : ℕ) :
    heightClear e n d h = if d < h then heightFactor e n h *
      heightWays e n h (h-(d+1)) 1 else 0 := by
  by_cases hh : d < h
  · rw [if_pos hh,←height_pin]
    unfold heightClear scoreSlice
    apply congrArg unifMean
    funext x
    simp only [heightWord,lid_all,marginEvent]
    by_cases hx : count x e = h
    · rw [hx,if_congr (by omega : oppMax e (count x)+d<h ↔
        oppMax e (count x) ≤ h-(d+1)) rfl rfl]
    simp [pin,hx]
  rw [if_neg hh,heightClear,scoreSlice,unifMean]
  refine sum_eq_zero fun x _ => ?_
  simp only [pin,marginEvent]
  split_ifs <;> first | omega | simp

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.height_winner
#print axioms Votes.Phase.Sparse.lid_all
#print axioms Votes.Phase.Sparse.height_clear

