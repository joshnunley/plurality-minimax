import VoteChargeMix

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem charge_scalar {g v h u N : ℝ}
    (hu : 0 < u) (hm : u ≤ 1) (hn : 0 ≤ N) (hd : 0 < d)
    (hv : 0 < v) (hr : 0 < r) (hh : 0 < h) (he : r+h = 1)
    (hc : N*d^2*(1-u) < u*(u-d*(1-u)))
    (h₁ : u*r*g ≤ d*r*v) (h₂ : (r-N*d*(1-u)/u*h)*g ≤ d*r*v) :
    g < (d+h)*v := by
  by_contra! hbad
  have h₃ := (mul_le_mul_of_nonneg_left hbad (mul_pos hu hr).le).trans h₁
  have h₄ : u*(d+h) ≤ d := by
    apply le_of_mul_le_mul_right _ (mul_pos hr hv)
    linarith only [h₃]
  have hr' : u-d*(1-u) ≤ u*r := by
    linarith only [h₄,congrArg (fun z : ℝ => u*z) he]
  have h₅ : N*d*(1-u)*(d+h) < u*r := by
    apply lt_of_mul_lt_mul_left _ hu.le
    have hn' := mul_nonneg (mul_nonneg hn hd.le) (sub_nonneg.mpr hm)
    linarith only [hc,mul_le_mul_of_nonneg_left hr' hu.le,mul_le_mul_of_nonneg_left h₄ hn']
  have hz : N*d*(1-u)/u*(d+h) < r := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hu]
    linarith only [h₅]
  have hp : 0 ≤ r - N*d*(1-u)/u*h := by
    have hp' := mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg hn hd.le) (sub_nonneg.mpr hm)) hu.le) hd.le
    linarith only [hz,hp']
  linarith only [(mul_le_mul_of_nonneg_left hbad hp).trans h₂,
    mul_lt_mul_of_pos_right hz (mul_pos hh hv)]

def Budget (p : Dist A) (b : A) (n : ℕ) :=
  n*(cutoff A n)^2*residualMass p b <
    (1-residualMass p b)*(1-residualMass p b-cutoff A n*residualMass p b)

theorem paid_by_lead (hp : Profile p a b) (hn : 9 ≤ n)
    (hq : q.val = mix a r p.val) (hr : 0 < r) (hu : r ≤ 1)
    (hb : 0 < q.val b) (ha : q.val b < q.val a)
    (ht : NeedTie p a b n) (hc : Budget p b n) :
    1-law (P A n) q.val a + law (P A n) q.val b <
      (cutoff A n + (q.val a-q.val b))*change (P A n) q (move b a) b := by
  have hh : 0 < n := by omega
  have hd := cutoff_pos (A:=A) hh
  have hv : 0 < change (P A n) q (move b a) b := by
    rw [reverse_change];exact neg_pos.mpr ((transfers hh).strict q a b hb ha)
  have hs : r+(q.val a-q.val b) = 1 := by
    rw [hq]
    simp only [mix,pure,if_true,if_neg hp.1,hp.2.2.1]
    ring
  obtain ⟨hz,hm⟩ := residual_bounds hp
  have h₀ : 0 < 1-residualMass p b := by linarith only [hm]
  have h₁ := sub_le_self (1:ℝ) hz
  have hy := div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hd.le) hz) h₀.le
  apply charge_scalar h₀ h₁ (Nat.cast_nonneg n) hd hv hr (sub_pos.mpr ha) hs
  · rw [sub_sub_cancel]
    exact hc
  · have h := charged_average hh hp hq hr hu h₀.le le_rfl
      (linear_charge hp hn ht h₁ le_rfl (by simp))
    simpa only [zero_mul,sub_zero] using h
  rw [sub_sub_cancel,show q.val a-q.val b=1-r by linarith only [hs]]
  have h := charged_average hh hp hq hr hu zero_le_one hy
    (linear_charge hp hn ht le_rfl hy (by rw [div_mul_cancel₀ _ h₀.ne'];linarith only))
  simpa only [one_mul] using h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.charge_scalar
#print axioms Votes.Phase.Sparse.paid_by_lead

