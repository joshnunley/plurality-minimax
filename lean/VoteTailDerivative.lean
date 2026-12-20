import VoteTailPolynomial

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem sum_difference (k x : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    binSum k n (fun j => g (j+1)-g j) x =
    binSum k n (fun j => g (j+1)) x - binSum k n g x := by
  simp only [binSum,mul_sub _ (g _) (g _),sum_sub_distrib]

theorem bin_derivative (k x : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    HasDerivAt (binSum k (n+1) g) (↑(n+1) * binSum k n (fun j => g (j+1)-g j) x) x := by
  induction n generalizing g with
  | zero =>
    have he : binSum k 1 g = fun r => (1+r)*g 1 + (k-r)*g 0 := by
      funext r
      rw [sum_step k r 0]
      simp [binSum,binWeight]
    rw [he]
    convert! ((((hasDerivAt_id' x).const_add 1).mul_const (g 1)).add
      (((hasDerivAt_id' x).const_sub k).mul_const (g 0))) using 1
    simp [binSum,binWeight,sub_eq_add_neg]
  | succ n ih =>
    have he : binSum k (n+1+1) g = fun r =>
        (1+r)*binSum k (n+1) (fun j => g (j+1)) r + (k-r)*binSum k (n+1) g r :=
      funext fun r => sum_step k r (n+1) g
    rw [he]
    convert! ((((hasDerivAt_id' x).const_add 1).mul (ih (fun j => g (j+1)))).add
      (((hasDerivAt_id' x).const_sub k).mul (ih g))) using 1
    have hf := sum_step k x n (fun j => g (j+1)-g j)
    simp only [Nat.cast_succ]
    linarith only [sum_difference k x (n+1) g,hf,congrArg (fun y : ℝ => (n:ℝ)*y) hf]

def upperPoly (k : ℝ) (n h : ℕ) := binSum k n (fun j => if h < j then 1 else 0)

theorem upper_deriv (k x : ℝ) (n h : ℕ) (hh : h ≤ n) :
    HasDerivAt (upperPoly k (n+1) h) (↑(n+1)*binWeight k x n h) x := by
  let g := fun j : ℕ => if h<j then (1:ℝ) else 0
  have he (j : ℕ) : g (j+1)-g j = if j=h then 1 else 0 := by
    unfold g
    split <;> split <;> split <;> first | omega | norm_num
  have hd := bin_derivative k x n g
  have hu : binSum k n (fun j => g (j+1)-g j) x = binWeight k x n h := by
    simp [binSum,he,mul_ite,mem_range,hh]
  rw [hu] at hd
  exact hd

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.bin_derivative
#print axioms Votes.Phase.Sparse.upper_deriv

