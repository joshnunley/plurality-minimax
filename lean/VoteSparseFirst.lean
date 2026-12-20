import VoteSparsePeak

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem first_compare (hn : 0 < n) (ha : Leads p a) (hd : 0 ≤ d) :
    risk (P A n) p.val d a ≤ p.val a - squares p + d*(1-p.val a) := by
  cases n with
  | zero => omega
  | succ n =>
    have he (π : Equiv.Perm A) :
        risk (first (n:=n)) (pull p π).val d (π.symm a) =
        p.val a - squares p + d*(1-p.val a) := by
      have hs : ∑ j, p.val (π j) * p.val (π j) = squares p := by
        simpa only [squares,sq] using Equiv.sum_comp π (fun j => p.val j * p.val j)
      simp only [risk,first_law]
      simp only [pull,Equiv.apply_symm_apply,hs]
    have h := bayes p a d (boost_aligned _ _ hd ha) (plurality_top (n:=n+1)) first
    simp only [he,risk_label,sum_const,nsmul_eq_mul,card_univ] at h
    exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr Fintype.card_pos)

theorem lead_small (hn : 0 < n) (ha : Leads p a) (hd : 0 ≤ d)
    (h : bench A d < risk (P A n) p.val d a) :
    p.val a < 1-d+u A := by
  have h₀ := h.trans_le (first_compare hn ha hd)
  have hs := spread_single p a
  have hi := (spread_nonneg p).trans (squares_le ha)
  unfold bench at h₀
  by_contra! hh
  linarith only [h₀,hs,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hh)]

theorem near_one (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    1 - cutoff A n ≤ 2 * (n:ℝ)^2 * u A := by
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  have h : Force.maxMean (uniform A) n ≤ 1+(n:ℝ)^2*u A :=
    peak_lead (a:=i) (p:=uniform A) (fun _ => le_rfl) hn
  have he : slope A n ≤ 1-u A+(n:ℝ)^2*u A := by
    change Force.maxMean (uniform A) n - n * u A ≤ _
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith only [h,le_mul_of_one_le_left (u_pos A).le hn']
  have hs : 1-u A ≤ slope A n := by
    have ht := cutoff_le_one (A:=A) hn
    rwa [cutoff,div_le_iff₀ (slope_pos hn),one_mul] at ht
  have hu : 1/2 ≤ slope A n := by linarith only [Rival.small_u A,hs]
  have hz : 0 ≤ (n:ℝ)^2*u A := mul_nonneg (sq_nonneg _) (u_pos A).le
  rw [sub_le_comm,cutoff,le_div_iff₀ (slope_pos hn)]
  linarith only [he,mul_le_mul_of_nonneg_left hu hz]

theorem threshold (hn : 0 < n) (ha : Leads p a)
    (h : bench A (cutoff A n) < risk (P A n) p.val (cutoff A n) a) :
    p.val a < 3*(n:ℝ)^2*u A := by
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [lead_small hn ha (cutoff_pos hn).le h,near_one A hn,
    le_mul_of_one_le_left (u_pos A).le (one_le_pow₀ h₀ (n:=2))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.first_compare
#print axioms Votes.Phase.Sparse.threshold

