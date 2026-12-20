import VoteAtomEvent

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def bernoulliAtom (l : ℕ) (v : ℝ) (k : ℕ) :=
  ∑ s : Fin l → Bool, if hits s = k then coeff (1-v) s else 0

open Classical in
def rivalProb (p : Dist A) (a : A) (l k : ℕ) : ℝ :=
  ∑ x : Sample A l, mass p.val x * (if rivalEvent a k (count x) then 1 else 0)

omit [Nontrivial A] in
theorem split_name (p : Dist A) (a : A) (ha : p.val a < 1) :
    ∃ q : Dist A, q.val a = 0 ∧ p.val = mix a (1-p.val a) q.val := by
  let z := fun i => if a=i then 0 else p.val i
  have hz : ∑ i, z i = 1-p.val a := by
    have he (i : A) : z i = p.val i - (if i=a then p.val a else 0) := by
      by_cases hi : a=i
      · simp [z,hi]
      simp [z,hi,Ne.symm hi]
    simp_rw [he]
    rw [sum_sub_distrib,Dist.total]
    simp
  have hd := sub_pos.mpr ha
  let q : Dist A := {
    val := fun i => z i/(1-p.val a)
    nn := fun i => div_nonneg (by unfold z;split <;> first | exact le_rfl | exact p.nn _) hd.le
    total := by rw [←sum_div,hz,div_self hd.ne'] }
  refine ⟨q,by simp [q,z],?_⟩
  funext i
  simp only [mix,q,mul_div_cancel₀ _ hd.ne',sub_sub_cancel]
  by_cases hi : a=i
  · subst i;simp [z,pure]
  simp [z,pure,hi]

omit [Nontrivial A] in
theorem rival_cap (p : Dist A) (a : A) (ha : p.val a < 1) (l k : ℕ)
    (hy : 0 ≤ y) (hc : ∀ j, j ≤ l → bernoulliAtom l (p.val a) j ≤ y) :
    rivalProb p a l k ≤ y := by
  classical
  obtain ⟨q,hq,he⟩ := split_name p a ha
  let f := fun v => if rivalEvent a k v then (1:ℝ) else 0
  change (∑ x : Sample A l, mass p.val x * f (count x)) ≤ y
  rw [he,order_mix]
  apply le_trans (b:=∑ x : Sample A l, mass q.val x * y)
  · refine sum_le_sum fun x _ => ?_
    by_cases hm : mass q.val x = 0
    · simp [hm]
    have hx (i : Fin l) : x i ≠ a := by
      intro hi
      exact hm (prod_eq_zero (mem_univ i) (by rw [hi,hq]))
    apply mul_le_mul_of_nonneg_left _ (mass_nn q x)
    by_cases hs : ∃ s : Fin l → Bool, rivalEvent a k (count (keep a (firstHits l (hits s)) x))
    · obtain ⟨s,hs⟩ := hs
      apply le_trans _ (hc (hits s) (hits_le s))
      refine sum_le_sum fun v _ => ?_
      have hn := coeff_nn (sub_nonneg.mpr ha.le) (sub_le_self 1 (p.nn a)) v
      unfold f
      split
      · rename_i hv
        have h : hits v = hits s := by
          rcases le_total (hits v) (hits s) with hl|hl
          · exact unique_event hx (hits_le v) (hits_le s) hl hv hs
          exact (unique_event hx (hits_le s) (hits_le v) hl hs hv).symm
        rw [mul_one,if_pos h]
      rw [mul_zero]
      split <;> first | exact hn | exact le_rfl
    push Not at hs
    simp only [f,hs,if_false,mul_zero,sum_const_zero]
    exact hy
  rw [←sum_mul,sum_mass _ q.total,one_mul]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.rival_cap

