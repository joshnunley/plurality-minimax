import VoteFieldPairMean

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def loneMean (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  unifMean (fun x : Sample A n => loneScore x)

def gapProduct (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  unifMean (fun x : Sample A n => (peak x:ℝ) * topGap x)

theorem gap_product_upper (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 0 < n) :
    gapProduct A n - ((n:ℝ)-1)*u A * gapMean A n ≤ loneMean A n +
      2 * u A * (maxMean (uniform A) n - loneMean A n) := by
  cases n with
  | zero => omega
  | succ n =>
    have h := mul_le_mul_of_nonneg_left (drop_margin_mean A n) (u_pos A).le
    rw [gapProduct,gap_mark,loneMean]
    rw [Nat.cast_succ] at h ⊢
    linarith only [h]

theorem lone_le_max (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :
    loneMean A n ≤ maxMean (uniform A) n := by
  apply avg_le
  intro x
  simp only [loneScore]
  split <;> first | exact le_rfl | positivity

theorem gap_nn (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :
    0 ≤ gapMean A n :=
  sum_nonneg fun x _ => mul_nonneg (mass_nn _ _) (topGap_nn x)

theorem margin_from_product (hn : 0 < n)
    (hc : maxMean (uniform A) n * gapMean A n ≤ gapProduct A n) :
    (slope A n + u A) * gapMean A n ≤ loneMean A n +
      2 * u A * (maxMean (uniform A) n - loneMean A n) := by
  apply le_trans _ (gap_product_upper A hn)
  change (maxMean (uniform A) n - (n:ℝ)*u A + u A) * gapMean A n ≤ _
  linarith only [hc]

theorem margin_from_product_simple (hn : 0 < n)
    (hc : maxMean (uniform A) n * gapMean A n ≤ gapProduct A n) :
    (slope A n + u A) * gapMean A n ≤ maxMean (uniform A) n := by
  apply le_trans (margin_from_product hn hc)
  have hv : 2 ≤ size A := by
    unfold size
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  have hu := (mul_le_mul_of_nonneg_right hv (u_pos A).le).trans_eq (size_u A)
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (lone_le_max A n))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gap_product_upper
#print axioms Votes.Phase.Sparse.lone_le_max
#print axioms Votes.Phase.Sparse.margin_from_product
#print axioms Votes.Phase.Sparse.margin_from_product_simple

