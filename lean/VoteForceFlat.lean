import VoteForcePrize

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

theorem margin (he : p.val a = p.val b) (hne : a ≠ b) (s : Fin n → Bool) :
    times s * win p a s b ≤ gain p a s b := by
  rw [gain_eq he hne]
  unfold win mean
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (residual_le a s x)) (Dist.nn _ _))
    (mass_nn p x)

/-- Uniform slope comparison for the positive support with the original field. -/
def Field (p : Dist A) (a : A) (n : ℕ) :=
  1 - p.val a ≤ cutoff A n * (maxMean p n - (n:ℝ)*p.val a)

theorem uniform_field (hn : 0 < n) (a : A) : Field (uniform A) a n := by
  change 1 - u A ≤ cutoff A n * slope A n
  rw [cutoff,div_mul_cancel₀ _ (slope_pos hn).ne']

omit [DecidableEq A] [Nontrivial A] in
theorem less_one (hne : a ≠ b) (hb : 0 < p.val b) : p.val a < 1 := by
  classical
  have hx := single_le_sum (f:=p.val) (fun j _ => p.nn j)
    (mem_erase.mpr ⟨hne.symm,mem_univ b⟩ : b ∈ univ.erase a)
  have hz := sum_erase_add univ p.val (mem_univ a)
  rw [p.total] at hz
  linarith only [hx,hz,hb]

theorem check_flat (hn : 0 < n) (h : Flat p a) (he : p.val a = p.val b)
    (hne : a ≠ b) (hb : 0 < p.val b) (hf : Field p a n) : Check p a b n := by
  intro s
  rw [flat_win hn h he hne]
  have hd := (cutoff_pos (A:=A) hn).le
  rcases le_total 1 (cutoff A n * times s) with ht|ht
  · have hw : 0 ≤ win p a s b := sum_nonneg fun x _ => mul_nonneg (mass_nn _ _) (Dist.nn _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (margin he hne s) hd)
    rw [←mul_assoc]
    exact le_mul_of_one_le_left hw ht
  have hsum := flat_win hn h he hne s
  rw [←he] at hsum
  have hx := mul_le_mul_of_nonneg_left (peak_flat h s) hd
  have hy := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (win_base hn h s))
  have hz : 1 - win p a s a ≤
      cutoff A n * (after p a s - (n-times s)*p.val a - times s*win p a s a) := by
    unfold Field at hf
    linarith only [hf,hx,hy]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (less_one hne hb))
  rw [mul_left_comm _ (cutoff A n),flat_prize hn h he hne]
  linarith only [hsum,mul_le_mul_of_nonneg_left hz (p.nn a)]

theorem check_uniform (hn : 0 < n) (hne : a ≠ b) : Check (uniform A) a b n :=
  check_flat hn (fun _ _ => rfl) rfl hne (u_pos _) (uniform_field hn a)

end Votes.Phase.Force
#print axioms Votes.Phase.Force.check_flat
#print axioms Votes.Phase.Force.check_uniform

