import VoteRunnerMean

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def countAtom (e : A) (n h : ℕ) :=
  unifMean (fun x : Sample A n => if count x e = h then (1:ℝ) else 0)

def countTail (e : A) (n h : ℕ) :=
  unifMean (fun x : Sample A n => if h < count x e then (1:ℝ) else 0)

def peakTail (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n h : ℕ) :=
  unifMean (fun x : Sample A n => if h < peak x then ((n:ℝ)-peak x) else 0) /
    (n - maxMean (uniform A) n)

theorem mass_above (e : A) (n h : ℕ) :
    above n h (sliceMass e n) = size A^n * countTail e n h := by
  rw [slice_mass_tail,uniform_total]
  rfl

theorem coincident_count (e : A) (hn : 2 ≤ n) [Nontrivial (others e)] :
    0 < (n:ℝ)-maxMean (uniform A) n := by
  apply pos_of_mul_pos_right _ (pow_pos (size_pos A) n).le
  rw [←opponent_total e]
  exact mul_pos (size_pos A) (rival_count_pos e hn)

theorem peak_above (e : A) (hn : 2 ≤ n) [Nontrivial (others e)] (h : ℕ) :
    above n h (rivalMass e n) = whole n (rivalMass e n) * peakTail A n h := by
  apply mul_left_cancel₀ (size_pos A).ne'
  rw [rival_mass_tail,uniform_total,←mul_assoc,opponent_total,peakTail,
    mul_assoc (size A ^ n),mul_div_cancel₀ _ (coincident_count e hn).ne']

theorem atom_erase (e : A) {h : ℕ} (hh : h ≤ n) :
    size A * regularVotes e n h =
    n * (size A-1) * size A ^ n * countAtom e (n-1) h := by
  by_cases ht : n=h
  · subst h
    rw [regularVotes,Nat.sub_self,Nat.cast_zero,mul_zero,mul_zero]
    by_cases hz : n=0
    · simp [hz]
    have he (x : Sample A (n-1)) : count x e ≠ n := by
      have hv : count x e ≤ n-1 := (card_filter_le _ _).trans_eq (by simp)
      omega
    simp [countAtom,unifMean,he]
  cases n with
  | zero => omega
  | succ n =>
    have hlt : h ≤ n := by omega
    have he := slice_count e h hlt
    rw [uniform_total] at he
    change size A ^ n * countAtom e n h = _ at he
    have hc := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq n h)
    simp only [Nat.cast_mul] at hc
    rw [Nat.add_sub_cancel,pow_succ (size A) n]
    rw [regularVotes,sliceMass,show n+1-h = n-h+1 by omega,pow_succ]
    rw [show n-h+1 = n+1-h by omega]
    rw [sliceMass] at he
    rw [size_others] at he ⊢
    linarith only [congrArg (fun r : ℝ => (↑(n+1):ℝ)*(size A-1)*size A*r) he,
      congrArg (fun r : ℝ => size A*(size A-1)^(n-h)*(size A-1)*r) hc]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.mass_above
#print axioms Votes.Phase.Sparse.peak_above
#print axioms Votes.Phase.Sparse.atom_erase

