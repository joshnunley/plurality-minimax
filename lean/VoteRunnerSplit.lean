import VoteRunnerTail

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem slice_split (e : A) (s : ℕ) (y : Sample (others e) l) :
    netAt e (l+s) (joinCounts e s y) =
    (↑(l+s):ℝ) * cutoff A (l+s) * ((size (others e)*peak y - l) *
      (1-winExtra e s y)) - (size A-2) * l := by
  rw [netAt,joinCounts_self,joinCounts_max,Nat.cast_add,add_sub_cancel_right,
    ←size_others,winExtra]
  rcases le_total s (peak y) with h|h
  · rw [max_eq_right h]
  rcases h.eq_or_lt with hh|hh
  · rw [max_eq_left h,hh]
  rw [show election (joinCounts e s y) e = 1 from extra_full e hh,sub_self,mul_zero,mul_zero,mul_zero,mul_zero]

omit [Nontrivial A] in
theorem uniform_residue (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (l : ℕ) :
    (∑ y : Sample A l, (size A*peak y - l)) = (size A)^l * (size A * slope A l) := by
  have hu (x : Sample A l) : mass (uniform A).val x = (u A)^l := by
    simp [mass,uniform]
  have hc : (Fintype.card (Sample A l):ℝ) = (size A)^l := by
    simp [Sample,size]
  rw [slope,unifMean]
  simp only [hu,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,hc]
  rw [mul_sub (size A),mul_left_comm (size A) (l:ℝ),size_u,mul_one,mul_sub,
    mul_left_comm (size A ^ l),←mul_assoc (size A ^ l),←mul_pow,size_u,one_pow,one_mul]

def sliceMass (e : A) (n s : ℕ) := (n.choose s:ℝ) * size (others e)^(n-s)

def baseExcess (e : A) [Nonempty (others e)] (n s : ℕ) :=
  sliceMass e n s * (size (others e) * slope (others e) (n-s))

def regularVotes (e : A) (n s : ℕ) := sliceMass e n s * (↑(n-s):ℝ)

def sliceNet (e : A) [Nonempty (others e)] (n s : ℕ) :=
  n * cutoff A n * (baseExcess e n s - rivalExcess e n s) -
    (size A - 2) * regularVotes e n s

theorem net_split (e : A) [Nonempty (others e)] (s : ℕ) (hs : s ≤ n) :
    (∑ x : Sample A n, if count x e = s then netPrize e x else 0) = sliceNet e n s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [net_slice]
  have hc : (Fintype.card (Sample (others e) l):ℝ) = size (others e) ^ l := by
    simp [Sample,size]
  simp only [sliceNet,regularVotes,baseExcess,sliceMass,rivalExcess,rivalMass,
    Nat.add_sub_cancel,slice_split,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    hc,←mul_sum]
  have he : ∀ y : Sample (others e) l,
      (size (others e)*peak y - l) * (1-winExtra e s y) =
      (size (others e)*peak y - l) -
        (size (others e)*(winExtra e s y*peak y) - l*winExtra e s y) := by
    intro y;ring
  simp_rw [he]
  rw [sum_sub_distrib,uniform_residue,sum_sub_distrib,←mul_sum (a:=size (others e)),←mul_sum (a:=(l:ℝ))]
  unfold extraMass extraPeak
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.slice_split
#print axioms Votes.Phase.Sparse.uniform_residue
#print axioms Votes.Phase.Sparse.net_split

