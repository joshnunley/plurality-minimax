import VoteAtomCriterion

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def hits (s : Fin n → Bool) : ℕ := (univ.filter (fun i => s i = true)).card

def firstHits (n h : ℕ) (i : Fin n) : Bool := decide (i.val < h)

theorem times_hits (s : Fin n → Bool) : times s = (hits s:ℝ) := by
  simp [times,hits]

theorem hits_le (s : Fin n → Bool) : hits s ≤ n :=
  (card_filter_le _ _).trans_eq (by simp)

theorem hits_first {h : ℕ} (hh : h ≤ n) : hits (firstHits n h) = h := by
  have he : univ.filter (fun i => firstHits n h i = true) =
      univ.image (Fin.castLE hh) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,firstHits,decide_eq_true_eq,mem_image]
    constructor
    · exact fun h => ⟨⟨i.val,h⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact j.isLt
  rw [hits,he,card_image_of_injective _ (Fin.castLE_injective hh),card_univ,Fintype.card_fin]

omit [Nontrivial A] in
theorem condense (p : Dist A) (a : A) {s v : Fin n → Bool} (hh : hits s = hits v)
    (f : (A → ℕ) → ℝ) :
    mean p (fun x => f (count (keep a s x))) =
      mean p (fun x => f (count (keep a v x))) := by
  obtain ⟨l,t,he,hs,hu⟩ := collapse p a s
  obtain ⟨l',t',he',hv,hw⟩ := collapse p a v
  have ht : t = t' := by
    exact_mod_cast (show (t:ℝ) = t' by rw [←hs,←hv,times_hits,times_hits,hh])
  have hl : l=l' := by omega
  subst l' t'
  rw [hu f,hw f]

omit [Nontrivial A] in
theorem order_mix (p : Dist A) (a : A) (n : ℕ) (r : ℝ) (f : (A → ℕ) → ℝ) :
    (∑ y : Sample A n, mass (mix a r p.val) y * f (count y)) =
      ∑ x : Sample A n, mass p.val x *
        ∑ s : Fin n → Bool, coeff r s * f (count (keep a (firstHits n (hits s)) x)) := by
  rw [mix_sum p.total a r (fun y : Sample A n => f (count y))]
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ (α:=Sample A n))]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [mul_left_comm (mass p.val _) (coeff r s),←mul_sum]
  exact congrArg (coeff r s * ·) (condense p a (hits_first (hits_le s)).symm f)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.order_mix

