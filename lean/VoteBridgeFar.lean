import VoteBridgeFive

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

open Real

theorem exp_step : exp (11/50) ≤ 5/4 := by
  have h : (4:ℝ)/5 ≤ exp (-(11/50)) := by
    rw [show -(11/50:ℝ) = ↑(20:ℕ) * (-(11/1000)) by norm_num,exp_nat_mul]
    exact le_trans (b:=(1-11/1000:ℝ)^20) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (-(11/1000))]) _)
  rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _),show (4/5:ℝ)⁻¹ = 5/4 by norm_num] at h
  exact h

theorem exp_absorb {t : ℝ} (ht : 1024 ≤ t) : t*(5/4) ≤ exp (t/100) := by
  have h : 10000 ≤ exp 10 := by
    rw [show (10:ℝ) = ↑(100:ℕ)*(1/10) by norm_num,exp_nat_mul]
    exact le_trans (b:=(1/10+1:ℝ)^100) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)
  have hh := mul_le_mul h (add_one_le_exp (t/100-10)) (by linarith) (exp_pos _).le
  rw [←exp_add,add_sub_cancel] at hh
  linarith only [hh,ht]

theorem rate_small {m : ℝ} (hm : 3 ≤ m) (hv : m ≤ 3 ∨ 4 ≤ m) :
    (1-(1/m+3/50))*(1/4)*(m-1)⁻¹ + 1/100 ≤ 11/50*(1/m+3/50) := by
  have h : 0 < m := by linarith
  have h' : 0 < m-1 := by linarith
  have hs : 0 ≤ (m-3)*(m-4) := by
    rcases hv with hl|hl
    · rw [show m = 3 by linarith];norm_num
    exact mul_nonneg (by linarith) (by linarith)
  field_simp
  nlinarith [mul_pos h h']

omit [Nontrivial A] in
theorem distant_atom (e : A) [Nontrivial (others e)] (i : others e) {s : ℕ}
    (hm : 3 ≤ Fintype.card A) (hn : 1024 ≤ n) (hs : s ≤ n)
    (hb : (1/size A+3/50)*n ≤ (s:ℝ)) :
    (n:ℝ)*countAtom i (n-s-1) (s-1) ≤ 1 := by
  let a := 1/size A+3/50
  let v := 1/4 * u (others e)
  have h₀ : 3 ≤ size A := by unfold size;exact_mod_cast hm
  have hv : 0 ≤ v := mul_nonneg (by norm_num) (u_pos _).le
  have hs' : size A ≤ 3 ∨ 4 ≤ size A := by
    rcases le_or_gt (Fintype.card A) 3 with h|h
    · left;unfold size;exact_mod_cast h
    right;unfold size;exact_mod_cast (show 4 ≤ Fintype.card A by omega)
  have hq : (1-a)*v+1/100 ≤ 11/50*a := by
    unfold v u
    rw [size_others,←mul_assoc]
    exact rate_small h₀ hs'
  have ht : (↑(n-s-1):ℝ)*v + n/100 ≤ (s:ℝ)*(11/50) := by
    have hl : (↑(n-s-1):ℝ) ≤ (n:ℝ) - s := by
      rw [←Nat.cast_sub hs]
      exact Nat.cast_le.mpr (by omega)
    change a*n ≤ (s:ℝ) at hb
    linarith only [mul_le_mul_of_nonneg_right hl hv,mul_le_mul_of_nonneg_right hb hv,
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) n),hb]
  have ht' : (n:ℝ)*exp (↑(n-s-1:ℕ)*v) ≤ (5/4)^(s-1) := by
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 5/4)
    rw [←pow_succ]
    have hu : (s:ℝ) ≤ ↑(s-1+1:ℕ) := Nat.cast_le.mpr (by omega)
    calc
      _ = n*(5/4)*exp (↑(n-s-1:ℕ)*v) := by ring
      _ ≤ exp (n/100) * exp (↑(n-s-1:ℕ)*v) :=
        mul_le_mul_of_nonneg_right (exp_absorb (by exact_mod_cast hn)) (exp_pos _).le
      _ ≤ exp (↑(s-1+1:ℕ)*(11/50)) := by rw [←exp_add,exp_le_exp];linarith only [ht,hu]
      _ ≤ _ := by rw [exp_nat_mul];exact pow_le_pow_left₀ (exp_pos _).le exp_step _
  have ha := atom_moment i (n-s-1) (s-1) (show (1:ℝ) ≤ 5/4 by norm_num)
  rw [show (5/4:ℝ)-1 = 1/4 by norm_num] at ha
  have he : (1+v)^(n-s-1) ≤ exp (↑(n-s-1:ℕ)*v) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp v]) _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (5/4:ℝ)^(s-1))
  linarith only [mul_le_mul_of_nonneg_left (ha.trans he) (Nat.cast_nonneg (α:=ℝ) n),ht']

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.exp_step
#print axioms Votes.Phase.Sparse.exp_absorb
#print axioms Votes.Phase.Sparse.rate_small
#print axioms Votes.Phase.Sparse.distant_atom
