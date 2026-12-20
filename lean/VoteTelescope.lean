import VoteCarry

open Finset Function
noncomputable section
namespace Votes.Caps

theorem telescope {P F : ℕ → ℝ} {m : ℕ} (h : ∀ i < m, P i ≤ F i + P (i+1)) :
    P 0 ≤ ∑ i ∈ range m, F i + P m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    linarith only [ih (fun i hi => h i (by omega)),h m (by omega)]

namespace Boxes
variable {A : Type} (q : Boxes A) {l h : ℕ} {x r : ℝ}

def lineSum (x r : ℝ) (l h : ℕ) :=
  ∑ g ∈ Icc 1 q.n, q.pot x r l h g
def charged (x r : ℝ) (l h : ℕ) :=
  ∑ g ∈ Icc 1 q.n, q.grouped x r l h g

theorem advance (hx : 1 ≤ x) (hr : 1 ≤ r) (hl : 1 ≤ l) (h : ℕ) :
    q.lineSum x r l h ≤ q.charged x r l h + q.lineSum x r l (h+1) := by
  have hs := sum_le_sum (s:=Icc 1 q.n) fun _ hg =>
    q.pay_next hx hr hl h (mem_Icc.mp hg).1
  rw [sum_add_distrib] at hs
  exact hs.trans (add_le_add (le_refl _) (sum_shift (q.pot_nn hx hr l (h+1))
    (n:=q.n) (fun j hj => q.pot_vanish x r (by omega)) 3))

theorem total_grouped (hx : 1 ≤ x) (hr : 1 ≤ r) (hl : 1 ≤ l) {m : ℕ} (hm : q.n < l+m) :
    0 ≤ ∑ h ∈ range m, q.charged x r l h := by
  have h := telescope (m:=m) (fun i _ => q.advance hx hr hl i)
  have he : q.lineSum x r l m = 0 :=
    sum_eq_zero fun _ _ => q.pot_vanish x r (Or.inr hm)
  rw [he,add_zero] at h
  exact le_trans (sum_nonneg fun i _ => q.pot_nn hx hr l 0 i) h

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.total_grouped

