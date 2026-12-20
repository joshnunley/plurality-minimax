import VoteFieldSurvive

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


/-- Give a single designated name weight z and every other name weight 1. -/
def dilutePeak (e : A) (n : ℕ) (z : ℝ) :=
  ∑ x : Sample A n, z^(count x e) * (peak x:ℝ)

def diluteHead (e : A) (n : ℕ) (z : ℝ) :=
  ∑ y : Sample A n, z^(count y e) * (peak (addVote e y):ℝ)

omit [Nontrivial A] in
theorem dilute_derivative (e : A) (n : ℕ) (z : ℝ) :
    HasDerivAt (dilutePeak e (n+1)) (↑(n+1) * diluteHead e n z) z := by
  let f := fun c : A → ℕ => z^(c e - 1) * (↑(univ.sup c : ℕ):ℝ)
  have he (y : Sample A n) :
      f (addCount e 1 (count y)) = z^(count y e) * (peak (addVote e y):ℝ) := by
    have ht : addCount e 1 (count y) = count (addVote e y) := (funext (count_add e y)).symm
    rw [ht]
    change z^(count (addVote e y) e - 1) * (peak (addVote e y):ℝ) = _
    rw [count_add,if_pos rfl,Nat.add_sub_cancel_left]
  have hh := mark_sum e f n
  simp_rw [he] at hh
  unfold diluteHead
  rw [←hh]
  refine HasDerivAt.fun_sum (A:=fun (x : Sample A (n+1)) (w : ℝ) =>
    w^(count x e) * (peak x:ℝ)) fun x _ => ?_
  rw [show (count x e:ℝ)*f (count x) =
    (count x e:ℝ)*z^(count x e - 1) * peak x from (mul_assoc _ _ _).symm]
  exact (hasDerivAt_pow (count x e) z).mul_const _

omit [Nontrivial A] in
theorem dilute_zero (e : A) [Nonempty (others e)] (n : ℕ) :
    dilutePeak e n 0 = size (others e)^n * maxMean (uniform (others e)) n := by
  have he (x : Sample A n) : (0:ℝ)^(count x e) * (peak x:ℝ) =
      if count x e = 0 then (peak x:ℝ) else 0 := by
    split
    · next h => simp [h]
    next h => rw [zero_pow h,zero_mul]
  unfold dilutePeak
  simp_rw [he]
  unfold peak
  rw [no_exception e (fun c => (↑(univ.sup c : ℕ):ℝ)) n]
  change (∑ y : Sample (others e) n, (peak (includeOthers e ∘ y):ℝ)) = _
  simp_rw [lift_peak]
  rw [uniform_total]
  rfl

theorem dilute_one (e : A) (n : ℕ) :
    dilutePeak e n 1 = size A^n * maxMean (uniform A) n := by
  simp only [dilutePeak,one_pow,one_mul]
  rw [uniform_total]
  rfl

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.dilute_derivative
#print axioms Votes.Phase.Sparse.dilute_zero
#print axioms Votes.Phase.Sparse.dilute_one

