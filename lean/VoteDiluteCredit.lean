import VoteDiluteMinorant

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def tieCredit (x : Sample A n) := 1 - loneFlag x / 2 + crowd x / 12

omit [Nontrivial A] in
theorem credit_upper (x : Sample A n) [Nonempty A] :
    tieCredit x ≤ (7/12) * crowd x := by
  have hp := card_pos.mpr (has_winner x)
  unfold tieCredit loneFlag crowd
  split
  · next he => rw [he];norm_num
  have hh : (2:ℝ) ≤ (winners x).card :=
    by exact_mod_cast (by omega : 2 ≤ (winners x).card)
  linarith only [hh]

omit [Nontrivial A] in
theorem credit_clean (hn : 9 ≤ n) (x : Sample A n) (hx : peak x = 1) :
    tieCredit x ≤ (1/5) * crowd x := by
  have hp : 0 ≤ loneFlag x := by unfold loneFlag; split <;> norm_num
  rw [tieCredit,crowd_one x hx]
  linarith only [hp,show (9:ℝ) ≤ n by exact_mod_cast hn]

theorem dilute_prefactor (A : Type) [Fintype A] [Nontrivial A]
    (hm : 40 ≤ Fintype.card A) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1) :
    14/15 * (1+n*u A*(1-z)) ≤ diluteWeight A n z := by
  have hu : u A ≤ 1/40 := by
    have hh : (40:ℝ) ≤ size A := by unfold size;exact_mod_cast hm
    linarith only [(mul_le_mul_of_nonneg_right hh (u_pos A).le).trans_eq (size_u A)]
  have hh : 14/15 ≤ (1-u A)^2 := by
    nlinarith only [hu,sq_nonneg (u A)]
  apply le_trans _ (dilute_weight_lower A n hz ht)
  have := sub_nonneg.mpr ht
  have := u_pos A
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem name_gap (x : Sample A n) {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1)
    (hn : 0 < n) (hu : (n:ℝ) * u A ≤ 1/4) :
    3/4 * (1-z) ≤ nameAverage z x - z^(peak x) := by
  have hp : z^(peak x) ≤ z := by
    simpa only [pow_one] using pow_le_pow_of_le_one hz ht (show 1 ≤ peak x from positive_peak hn x)
  linarith only [hp,name_average_lower x hz,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.credit_upper
#print axioms Votes.Phase.Sparse.credit_clean
#print axioms Votes.Phase.Sparse.dilute_prefactor
#print axioms Votes.Phase.Sparse.name_gap

