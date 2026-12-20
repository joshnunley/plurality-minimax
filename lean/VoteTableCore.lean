import VoteTableShift

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

/-- The test with no extra zero names. The endpoints z=0, x=1 supply
the comparison between adjacent uniform field sizes. -/
def Core (n : ℕ) :=
  ∀ r : ℕ, ∀ z x : ℝ, 0 ≤ z → z ≤ 1 → 1 ≤ x → test n r r z x

theorem shift_v (n r : ℕ) : v n (↑(r+1):ℝ) 0 1 = base n r := by
  unfold base v run
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  congr 1
  simp only [coef]
  split
  · rename_i hc
    rw [outer_zero hc.1,outer_one hc.1]
  rfl

theorem adjacent (hn : 0 < n) (ht : Core n) (r : ℕ) :
    base n (↑(r+1):ℝ) * ((r:ℝ)+3)^(n-1) ≤
      ((↑(r+1):ℝ)+3)^(n-1) * base n r := by
  have h := ht (r+1) 0 1 le_rfl zero_le_one le_rfl
  rw [test,shift_v] at h
  have h₀ : diff n (↑(r+1):ℝ) 0 1 = 0 := by simp [diff,run]
  rw [h₀,sub_zero,one_mul,show 1+1+(↑(r+1):ℝ)+0 = (r:ℝ)+3 by push_cast;ring] at h
  have he : ((r:ℝ)+3)^n = ((r:ℝ)+3)^(n-1) * ((r:ℝ)+3) :=
    by rw [←pow_succ,Nat.sub_add_cancel hn]
  rw [he] at h
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<r+3 by positivity)
  linarith only [h]

theorem step (hn : 0 < n) (ht : Core n) (hz : 0 ≤ z) (hx : 1 ≤ x)
    (he : test n r m z x) : test n r (↑(m+1):ℝ) z x := by
  have hp : 0 ≤ v n r z x := v_nn hz hx n r
  have hx' : 0 ≤ x := by linarith
  have hb : 0 ≤ base n (↑(m+1):ℝ) := v_nn zero_le_one le_rfl _ _
  rw [test] at he ⊢
  rcases le_total ((x+1+r+z)^n - diff n r z x) 0 with hf|hf
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx' hb) hf).trans (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < ((m:ℝ)+3)^(n-1) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (adjacent hn ht m) (mul_nonneg hx' hf)
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ ((↑(m+1):ℝ)+3)^(n-1) by positivity)
  linarith only [h₁,h₂]

theorem scalar (hn : 0 < n) (ht : Core n) (m : ℕ) : Scalar m n := by
  intro r hr z x hz hu hx
  suffices h : ∀ l : ℕ, r ≤ l → test n r l z x from h (m-3) hr
  intro l hl
  induction hl with
  | refl => exact ht r z x hz hu hx.le
  | step _ ih => exact step hn ht hz hx.le ih

theorem cutoff_from_core (hn : 0 < n) (ht : 5 ≤ n → Core n) : Conclusion A n :=
  cutoff_from_scalar hn (fun _ hk => scalar hn (ht hk) _)

end Votes.Phase.Table
#print axioms Votes.Phase.Table.adjacent
#print axioms Votes.Phase.Table.cutoff_from_core

