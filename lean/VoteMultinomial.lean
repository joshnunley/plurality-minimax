import VoteKernel

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} [DecidableEq A]

theorem bump_tail (p : A → ℝ) (w : A → Coefs) {a : A} {S : List A} (ha : a ∉ S)
    (ih : ∀ n, ∑ b ∈ S.toFinset, p b * kernel p (bump w b) S n = derivC (kernel p w S) n)
    (n : ℕ) :
    ∑ b ∈ S.toFinset, p b * kernel p (bump w b) (a::S) n =
      times (piece (p a) (w a)) (derivC (kernel p w S)) n := by
  calc
    _ = ∑ b ∈ S.toFinset, ∑ i ∈ range (n+1),
        piece (p a) (w a) i * (p b * kernel p (bump w b) S (n-i)) := by
      refine sum_congr rfl fun b hb => ?_
      have h : b ≠ a := fun he => ha (he ▸ List.mem_toFinset.mp hb)
      rw [kernel,bump_other w h,times,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_comm,times]
      exact sum_congr rfl fun i _ => by rw [←mul_sum,ih]

theorem kernel_step (p : A → ℝ) (w : A → Coefs) {S : List A} (hS : S.Nodup) (n : ℕ) :
    ∑ b ∈ S.toFinset, p b * kernel p (bump w b) S n = derivC (kernel p w S) n := by
  induction S generalizing n with
  | nil => simp [kernel,derivC]
  | cons a S ih =>
    obtain ⟨ha,hS'⟩ := List.nodup_cons.mp hS
    rw [List.toFinset_cons,sum_insert (by simpa using ha),bump_head p w ha,
      bump_tail p w ha (ih hS'),kernel,times_step]

theorem kernel_at_zero (p : A → ℝ) (w : A → Coefs) {S : List A} (hS : S.Nodup) :
    kernel p w S 0 = ∏ b ∈ S.toFinset, w b 0 := by
  induction S with
  | nil => simp [kernel]
  | cons a S ih =>
    obtain ⟨ha,hS'⟩ := List.nodup_cons.mp hS
    rw [List.toFinset_cons,prod_insert (by simpa using ha)]
    simp [kernel,times,piece,ih hS',atom]

variable [Fintype A]

def moments (p : A → ℝ) (w : A → Coefs) (n : ℕ) :=
  ∑ x : Sample A n, mass p x * ∏ a, w a (count x a)

theorem moments_step (p : A → ℝ) (w : A → Coefs) (n : ℕ) :
    moments p w (n+1) = ∑ a, p a * moments p (bump w a) n := by
  unfold moments
  calc
    _ = ∑ z : A × Sample A n, p z.1 * (mass p z.2 * ∏ a, bump w z.1 a (count z.2 a)) := by
      symm
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) _ _ fun z => ?_
      change _ = mass p (addVote z.1 z.2) * ∏ a, w a (count (addVote z.1 z.2) a)
      simp only [count_add,bump]
      simp [mass,addVote,Fin.prod_univ_succ,mul_assoc]
    _ = _ := by rw [Fintype.sum_prod_type];simp_rw [mul_sum]

/-- Multinomial expansion for arbitrary functions of each candidate's count.
The sample is still the original ordered string of independent draws. -/
theorem multinomial (p : A → ℝ) (w : A → Coefs) {S : List A}
    (hS : S.Nodup) (hu : S.toFinset = univ) (n : ℕ) :
    moments p w n = (n.factorial:ℝ) * kernel p w S n := by
  induction n generalizing w with
  | zero =>
    rw [kernel_at_zero p w hS,hu]
    simp [moments,mass,count]
  | succ n ih =>
    rw [moments_step]
    simp_rw [ih]
    have he := kernel_step p w hS n
    rw [hu] at he
    simp_rw [mul_left_comm (p _) (n.factorial:ℝ)]
    rw [←mul_sum,he,derivC,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring

end Votes.Caps
#print axioms Votes.Caps.multinomial

