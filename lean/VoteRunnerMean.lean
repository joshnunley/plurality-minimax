import VoteRunnerMargin

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def gapMean (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  unifMean (fun x : Sample A n => topGap x)

theorem uniform_total (A : Type) [Fintype A] [Nonempty A] (f : Sample A n → ℝ) :
    (∑ x, f x) = size A ^ n * unifMean f := by
  have hh (x : Sample A n) : mass (uniform A).val x = (u A)^n := by
    simp [mass,uniform]
  rw [unifMean]
  simp only [hh,←mul_sum,←mul_assoc,←mul_pow,size_u,one_pow,one_mul]

theorem opponent_total (e : A) (n : ℕ) :
    size A * whole n (rivalMass e n) =
      size A ^ n * (n - maxMean (uniform A) n) := by
  rw [rival_mass_total,uniform_total]
  congr 1
  simp only [unifMean,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ (uniform A).total,one_mul]
  rfl

theorem opponent_excess (e : A) (hn : 0 < n) :
    cutoff A n * (size A * whole n (rivalExcess e n)) =
    (size A-1) * size A ^ n * (1 - cutoff A n * gapMean A n) := by
  have hh := uniform_excess A hn
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hc : (Fintype.card (Sample A n):ℝ) = size A ^ n := by simp [Sample,size]
  rw [hc] at hh
  rw [opp_all,mul_sub,hh,uniform_total A (fun x : Sample A n => topGap x),gapMean]
  ring

theorem gap_discount (hn : 0 < n) (e : A) [Nontrivial (others e)] :
    cutoff A n * gapMean A n ≤ 1 := by
  have hv : 1 < size A := by
    unfold size
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  have hx (x : Sample A n) :
      0 ≤ oppWord e x := by
    apply mul_nonneg _ (Dist.nn _ _)
    apply sub_nonneg.mpr
    rw [←count_total x,←reg_sum e (fun i => (count x i:ℝ))]
    have he := sum_le_sum (s:=univ.erase e) (fun i hi =>
      Nat.cast_le (α:=ℝ) |>.mpr (show count x i ≤ oppMax e (count x) from le_sup hi))
    rwa [sum_const,nsmul_eq_mul,reg_card] at he
  have hh := opponent_excess e hn
  rw [opp_whole] at hh
  have hp : 0 < (size A-1)*size A^n := mul_pos (sub_pos.mpr hv) (pow_pos (size_pos A) _)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (cutoff_pos hn).le (mul_nonneg (size_pos A).le
      (sum_nonneg fun x _ => hx x))).trans_eq hh) hp)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.opponent_total
#print axioms Votes.Phase.Sparse.opponent_excess
#print axioms Votes.Phase.Sparse.gap_discount

