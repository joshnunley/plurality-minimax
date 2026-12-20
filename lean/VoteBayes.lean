import VoteScore

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- The permutation prior is invariant under relabeling. -/
def payoff (R : Rule A n) (p : Dist A) (w : A → ℝ) (π : Equiv.Perm A) :=
  ∑ j, w (π j) * law R (pull p π).val j

theorem total_payoff (R : Rule A n) (p : Dist A) (w : A → ℝ) :
    ∑ π, payoff R p w π = ∑ x, ∑ j, (R x).val j * score p w x j := by
  simp only [payoff, law, score, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun π _ => by ring

theorem payoffs_ordered (p : Dist A) (w : A → ℝ) (hw : aligned p w)
    {R : Rule A n} (hR : top R) (S : Rule A n) :
    ∑ π, payoff S p w π ≤ ∑ π, payoff R p w π := by
  rw [total_payoff, total_payoff]
  exact sum_le_sum fun x _ => score_optimal p w hw hR S x

def boost (p : Dist A) (i : A) (d : ℝ) (j : A) :=
  p.val j + if j = i then d else 0

theorem boost_aligned (p : Dist A) (i : A) {d : ℝ} (hd : 0 ≤ d)
    (hi : ∀ j, p.val j ≤ p.val i) : aligned p (boost p i d) := by
  intro a b h
  unfold boost at h
  by_cases hb : b = i
  · subst b; exact hi a
  rw [if_neg hb] at h
  split at h <;> linarith

theorem risk_payoff (R : Rule A n) (p : Dist A) (i : A) (d : ℝ) (π : Equiv.Perm A) :
    risk R (pull p π).val d (π.symm i) =
      p.val i + d - payoff R p (boost p i d) π := by
  have he : payoff R p (boost p i d) π =
      (∑ j, (pull p π).val j * law R (pull p π).val j) +
        d * law R (pull p π).val (π.symm i) := by
    simp only [payoff, boost, add_mul, sum_add_distrib, ← Equiv.eq_symm_apply,
      ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rfl
  unfold risk
  rw [he, show (pull p π).val (π.symm i) = p.val i from congrArg p.val (π.apply_symm_apply i)]
  ring

theorem bayes (p : Dist A) (i : A) (d : ℝ) (h : aligned p (boost p i d))
    {R : Rule A n} (hR : top R) (S : Rule A n) :
    ∑ π : Equiv.Perm A, risk R (pull p π).val d (π.symm i) ≤
      ∑ π : Equiv.Perm A, risk S (pull p π).val d (π.symm i) := by
  simp only [risk_payoff, sum_sub_distrib]
  exact sub_le_sub_left (payoffs_ordered p _ h hR S) _

variable [Nonempty A]

/-- Every Plurality comparison whose comparator leads is a lower bound
against *all* rules. No restriction is placed on how ties are broken by S. -/
theorem lower_bound {S : Rule A n} {B d : ℝ} (hb : Bounds S d B)
    (p : Dist A) (i : A) (h : aligned p (boost p i d)) :
    risk (plurality (n := n)) p.val d i ≤ B := by
  have ht := (bayes p i d h plurality_top S).trans
    (sum_le_sum fun π _ => hb (pull p π) (π.symm i))
  simp only [risk_label, sum_const, nsmul_eq_mul, card_univ] at ht
  exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr Fintype.card_pos)

theorem lead_bound {S : Rule A n} {B d : ℝ} (hd : 0 ≤ d) (hb : Bounds S d B)
    (p : Dist A) (i : A) (hi : ∀ j, p.val j ≤ p.val i) :
    risk (plurality (n := n)) p.val d i ≤ B :=
  lower_bound hb p i (boost_aligned p i hd hi)

/-- It suffices that the comparison risks of Plurality be bounded
above by its risks at leading comparators. -/
theorem minimax_of_leading {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (p : Dist A) (i : A), ∃ (q : Dist A) (j : A), (∀ k, q.val k ≤ q.val j) ∧
      risk (plurality (n := n)) p.val d i ≤ risk (plurality (n := n)) q.val d j) :
    Minimax (plurality (A := A) (n := n)) d := by
  intro S B hb p i
  obtain ⟨q, j, hj, he⟩ := h p i
  exact he.trans (lead_bound hd hb q j hj)

/-- At zero ambiguity, Plurality is minimax for every sample and field size. -/
theorem full_coverage : Minimax (plurality (A := A) (n := n)) 0 := by
  intro S B hb p i
  apply lower_bound hb
  intro a b h
  simpa [boost] using h.le

end Votes

#print axioms Votes.bayes
#print axioms Votes.lead_bound
#print axioms Votes.minimax_of_leading
#print axioms Votes.full_coverage
