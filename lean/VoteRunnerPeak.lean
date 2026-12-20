import VoteRunnerWords

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem win_function (e : A) (n : ℕ) (f : ℕ → ℝ) :
    size A * (∑ x : Sample A n, f (count x e)*(plurality x).val e) =
    ∑ x : Sample A n, f (peak x) := by
  have hu (a : A) :
      (∑ x : Sample A n, f (count x a)*(plurality x).val a) =
      ∑ x : Sample A n, f (count x e)*(plurality x).val e := by
    let π := Equiv.swap a e
    have hh : π a = e := Equiv.swap_apply_left _ _
    refine Fintype.sum_equiv (label π) _ _ fun x => ?_
    rw [←hh,count_label,plurality_label]
  have h := sum_congr (s₁:=univ) rfl (fun a _ => hu a)
  rw [sum_const,card_univ,nsmul_eq_mul,←size, sum_comm] at h
  rw [←h]
  refine sum_congr rfl fun x _ => ?_
  have he (a : A) : f (count x a) * (plurality x).val a =
      f (peak x) * (plurality x).val a := by
    by_cases hx : (plurality x).val a = 0
    · simp [hx]
    rw [plurality_top x a hx]
  simp_rw [he]
  rw [←mul_sum,Dist.total,mul_one]

theorem rival_function (e : A) (n : ℕ) (f : ℕ → ℝ) :
    size A * (∑ s ∈ range (n+1), f s * rivalMass e n s) =
      ∑ x : Sample A n, f (peak x) * ((n:ℝ)-peak x) := by
  rw [←win_function e n (fun s => f s*((n:ℝ)-s))]
  congr 1
  calc
    _ = ∑ s ∈ range (n+1), ∑ x : Sample A n, f s * (if count x e = s then
          ((n:ℝ)-count x e)*(plurality x).val e else 0) := by
      refine sum_congr rfl fun s hs => ?_
      rw [←slice_rival e s (Nat.le_of_lt_succ (mem_range.mp hs)),mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hx : count x e ∈ range (n+1) := mem_range.mpr
        (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
      simp [mul_ite,hx,mul_assoc]

theorem rival_mass_total (e : A) (n : ℕ) :
    size A * whole n (rivalMass e n) =
    ∑ x : Sample A n, ((n:ℝ)-peak x) := by
  simpa only [whole,one_mul] using rival_function e n (fun _ => 1)

theorem rival_mass_tail (e : A) (n h : ℕ) :
    size A * above n h (rivalMass e n) =
    ∑ x : Sample A n, if h < peak x then ((n:ℝ)-peak x) else 0 := by
  rw [above,sum_filter]
  simpa only [ite_mul,one_mul,zero_mul] using
    rival_function e n (fun s => if h < s then 1 else 0)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.win_function
#print axioms Votes.Phase.Sparse.rival_mass_total
#print axioms Votes.Phase.Sparse.rival_mass_tail

