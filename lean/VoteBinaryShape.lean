import VoteBinaryDerivative
import VoteRayLog
open Finset Function
noncomputable section
namespace Votes
namespace Binary
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
variable {a b : A}

open Ray
variable [Nontrivial A]

theorem endpoint (hn : 0 < n) : response (P A n) 1 = 1 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let x : Sample A n := fun _ => a
  have he : lead a 1 = (pure a).val := by funext i; simp [lead]
  rw [on_ray a zero_le_one le_rfl,he,law,sum_eq_single x]
  · have hw : winners x = {a} := by
      apply exact_winners x _ n (singleton_nonempty _)
      · simp [count,x]
      · intro i hi
        simp only [mem_singleton] at hi
        simpa [count,x,Ne.symm hi] using hn
    have hv := singleton_winner x _ hw a
    change mass (pure a).val x * (plurality x).val a = _
    rw [hv]
    simp [mass,pure,x]
  · intro y _ hy
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hy
    change y k ≠ a at hk
    have hm : mass (pure a).val y = 0 :=
      prod_eq_zero (mem_univ k) (by simp [pure,hk.symm])
    rw [hm,zero_mul]
  simp

def density (n : ℕ) (x : ℝ) := (1-x^2)^(n/2)

theorem bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ density n x ∧ density n x ≤ 1 := by
  have hn : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  exact ⟨pow_nonneg hn _,pow_le_one₀ hn (by nlinarith)⟩

theorem density_ratio {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hz : 0 ≤ z) (hl : y + z ≤ 1) (n : ℕ) :
    density n x * density n (y+z) ≤ density n y * density n (x+z) := by
  rw [density,density,density,density,← mul_pow,← mul_pow]
  have h₀ : 0 ≤ 1-x^2 := by nlinarith
  have h₁ : 0 ≤ 1-(y+z)^2 := by nlinarith
  apply pow_le_pow_left₀ (mul_nonneg h₀ h₁)
  have hy : 0 ≤ y := hx.trans h
  have hp : 0 ≤ (y-x)*z*(2+2*x*y+(x+y)*z) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hz) (by positivity)
  linarith only [hp]

theorem linear_bound (hm : Fintype.card A = 2) (n : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hu : z ≤ 1) :
    response (P A (n+1)) z ≤ 1/2 + slope A (n+1)*z := by
  let c := slope A (n+1)
  have hc : 0 < c := slope_pos (Nat.succ_pos _)
  let f (x : ℝ) := response (P A (n+1)) x - c*x
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (density n x*c-c) x := by
    simpa only [mul_one] using!
      (response_slope hm hx.1 hx.2 n).sub ((hasDerivAt_id' x).const_mul c)
  have ht : AntitoneOn f (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun x => density n x*c-c)
      (convex_Icc _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      fun x hx => sub_nonpos.mpr (mul_le_of_le_one_left hc.le (bounds (interior_subset hx) n).2)
  have he := ht (Set.left_mem_Icc.mpr zero_le_one) (show z ∈ Set.Icc (0:ℝ) 1 from ⟨hz,hu⟩) hz
  unfold f c at he
  rw [response_zero,half hm] at he
  linarith only [he]

end Binary
end Votes
#print axioms Votes.Binary.endpoint
#print axioms Votes.Binary.linear_bound
