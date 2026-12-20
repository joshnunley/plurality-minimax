import VotePrefixWeights

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

variable {W : Finset A}

def chargeWord (a b : A) (n t : ℕ) (x : Sample A l) (j : A) : ℝ :=
  n*cutoff A n * (((count x b:ℝ)-count x a)*boosted a t x b) -
    l * (pure b).val j * (1-boosted a t x a+boosted a t x b)

/-- A finite test using only counts on a set W. One extra ordinary
ballot j accounts for the factor p_b in the comparison. -/
def Prefix (W : Finset A) (a b e : A) (n l t : ℕ) :=
  ∀ h : ℕ, h ≤ l+1 →
    0 ≤ ∑ z : Sample A l × A,
      if count z.1 e + bonusIndex e z.2 ≤ h then
        mass (mask W) z.1 * mask W z.2 * chargeWord a b n t z.1 z.2 else 0

theorem word_balance (p : Dist A) (a b : A) (n l t : ℕ) :
    (∑ z : Sample A l × A, mass p.val z.1 * p.val z.2 * chargeWord a b n t z.1 z.2) =
      n*cutoff A n*Force.score p a b l t - p.val b*l*compareAt p a b l t := by
  rw [Fintype.sum_prod_type]
  have he (x : Sample A l) :
      (∑ j, mass p.val x * p.val j * chargeWord a b n t x j) =
      mass p.val x * (n*cutoff A n * (((count x b:ℝ)-count x a)*boosted a t x b) -
      l*p.val b*(1-boosted a t x a+boosted a t x b)) := by
    simp only [chargeWord,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,Dist.total,mul_one]
    simp only [pure,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,sum_ite_eq,mem_univ,if_true]
    ring
  simp_rw [he]
  have h₁ : (∑ x : Sample A l, mass p.val x * (1-boosted a t x a+boosted a t x b)) =
      compareAt p a b l t := by
    simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,sum_mass _ p.total]
    rfl
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (mass p.val _) ((n:ℝ)*cutoff A n),
    mul_left_comm (mass p.val _) ((l:ℝ)*p.val b),←mul_sum,h₁]
  rw [mul_comm (l:ℝ)]
  rfl

theorem prefix_enough (hf : Fits p W b e r) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ht : Prefix W a b e n l t) : Enough p a b n l t := by
  let f := fun z : Sample A l × A =>
    mass (mask W) z.1 * mask W z.2 * chargeWord a b n t z.1 z.2
  let d := fun z : Sample A l × A => count z.1 e + bonusIndex e z.2
  have hm (z : Sample A l × A) : d z ≤ l+1 := by
    apply Nat.add_le_add
    · exact (card_filter_le _ _).trans_eq (by simp)
    unfold bonusIndex
    split <;> omega
  have h := prefix_sum f d hr hu hm ht
  rw [Enough,←sub_nonneg,←word_balance]
  refine le_trans (mul_nonneg (pow_nonneg (p.nn b) (l+1)) h) ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => le_of_eq ?_
  rw [sample_tilt hf,hf z.2,pow_succ]
  unfold f d
  rw [pow_add]
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.word_balance
#print axioms Votes.Phase.Sparse.prefix_enough

