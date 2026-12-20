import VoteDiluteStep

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def nameAverage (z : ℝ) (x : Sample A n) := u A * ∑ i, z^(count x i)

def diluteAdv (z : ℝ) (x : Sample A n) := crowd x * (nameAverage z x - z^(peak x))

theorem dilute_symmetry (x : Sample A n) (z : ℝ) :
    ∑ i, diluteWord i z x = size A * diluteAdv z x := by
  have h (i : A) : diluteWord i z x =
      z^(count x i) * crowd x -
      size A * z^(peak x) * (if count x i = peak x then 1 else 0) := by
    unfold diluteWord
    split <;> first | next he => rw [he];ring | ring
  simp_rw [h]
  rw [sum_sub_distrib,←sum_mul,←mul_sum,sum_boole]
  change (∑ i, z^(count x i)) * crowd x - size A * z^(peak x) * crowd x = _
  rw [diluteAdv,nameAverage]
  linarith only [congrArg (fun r : ℝ => r * (∑ i, z^(count x i)) * crowd x) (size_u A)]

theorem dilute_identity (e : A) (n : ℕ) (z : ℝ) :
    dilutePeak e (n+1) z - (size A - 1 + z) * diluteHead e n z =
      size A^n * unifMean (fun x : Sample A n => diluteAdv z x) := by
  have h := sum_congr (s₁:=univ) rfl (fun i _ => dilute_permute e i n z)
  rw [sum_const,card_univ,nsmul_eq_mul,←size,sum_comm] at h
  simp_rw [dilute_symmetry] at h
  rw [←mul_sum] at h
  rw [dilute_step,←uniform_total]
  exact (mul_left_cancel₀ (size_pos A).ne' h).symm

def diluteMean (e : A) (n : ℕ) (z : ℝ) :=
  dilutePeak e n z / (size A - 1 + z)^n

def diluteWeight (A : Type) [Fintype A] (n : ℕ) (z : ℝ) :=
  (size A - 1)^2 * size A^n / (size A - 1 + z)^(n+2)

theorem dilute_pos (A : Type) [Fintype A] [Nontrivial A] {z : ℝ} (hz : 0 ≤ z) :
    0 < size A - 1 + z := by
  have hh : 1 < size A := by
    unfold size;exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  linarith only [hh,hz]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.dilute_symmetry
#print axioms Votes.Phase.Sparse.dilute_identity
#print axioms Votes.Phase.Sparse.dilute_pos

