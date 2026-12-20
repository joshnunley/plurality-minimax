import VoteTailSparseCount

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem sparse_discount (e : A) (hn : 83 ≤ n) (hm : n ≤ Fintype.card A)
    {a b : ℝ} (ha : r ≤ a) (hb : 0 ≤ a-1+u A) (hc : b ≤ 1-(a-1+u A)*(n*u A))
    (hd : 0 ≤ b) :
    b*(36/100) ≤ 1-countTail e n 1-r*countAtom e (n-1) 1 := by
  rw [pair_mass e (by omega)]
  have ht := sparse_single e (by omega) hm
  have hu := sparse_nonhits A (by omega : 1≤n) hm
  linarith only [mul_le_mul_of_nonneg_left ht hb,
    mul_le_mul_of_nonneg_right ha (count_atom_nn e (n-1) 1),
    mul_le_mul_of_nonneg_left hu hd,mul_le_mul_of_nonneg_right hc
      (pow_nonneg (sub_nonneg.mpr (u_lt_one A).le) (n-1))]

theorem sparse_pair_test (e : A) [Nontrivial (others e)] (hn : 83 ≤ n)
    (hm : n < Fintype.card A) (hr : r ≤ 14/5)
    (hc : Fintype.card A ≤ 4*n → r ≤ 37/20) :
    TailTests e n 1 r ∨ FarAtoms e n 1 := by
  have hu : u A ≤ 1/83 := by
    rw [u,one_div]
    exact inv_anti₀ (by norm_num) (by unfold size;exact_mod_cast hn.trans hm.le)
  have hm' : (n:ℝ) ≤ size A := by unfold size;exact_mod_cast hm.le
  have ht := (mul_le_mul_of_nonneg_right hm' (u_pos A).le).trans_eq (size_u A)
  have hx := sparse_prob_lower e hn hm.le
  have hv := (count_tail_unit e n 1).2
  have hh := ample_field (A:=A) (by omega) hn
  by_cases hs : (n:ℝ)*u A ≤ 1/6
  · apply wide_tail_test e (by omega) hn (by omega) (by omega) hr
    have hi := sparse_single e (by omega) hm.le
    have he := pow_le_one₀ (sub_nonneg.mpr (u_lt_one A).le) (sub_le_self _ (u_pos A).le)
      (n:=n-1)
    linarith only [mul_le_mul_of_nonneg_right hr (count_atom_nn e (n-1) 1),
      hi,hs,mul_le_mul_of_nonneg_left he
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (u_pos A).le)]
  left
  rcases le_total (Fintype.card A) (4*n) with hm₁|hm₂
  · have ha : size A ≤ 4*n := by unfold size;exact_mod_cast hm₁
    have hb : 1 ≤ 4*(n*u A) := by
      linarith only [size_u A,mul_le_mul_of_nonneg_right ha (u_pos A).le]
    have hw := sparse_discount e hn hm.le (hc hm₁) (by linarith [u_pos A])
      (b:=13/100) (by nlinarith [u_pos A]) (by norm_num)
    have hz := cap_exp_bound (m:=Fintype.card A) (r:=36/10)
      (by change 36/10 ≤ size A*_;linarith only [hx,hb]) (by norm_num) hv
    norm_num at hz
    exact ample_test e (by omega) hh (by linarith only [hw])
      (by linarith only [hw,hz]) le_rfl
  have ha : 4*(n:ℝ) ≤ size A := by unfold size;exact_mod_cast hm₂
  have hb : 4*(n*u A) ≤ 1 := by
    linarith only [size_u A,mul_le_mul_of_nonneg_right ha (u_pos A).le]
  have hw := sparse_discount e hn hm.le hr (by linarith [u_pos A])
    (b:=1/2) (by nlinarith [u_pos A]) (by norm_num)
  have hz := cap_exp_bound (m:=Fintype.card A) (r:=24/10)
    (by change 24/10 ≤ size A*_;linarith only [hx,hs]) (by norm_num) hv
  norm_num at hz
  exact ample_test e (by omega) hh (by linarith only [hw])
    (by linarith only [hw,hz]) le_rfl

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.sparse_discount
#print axioms Votes.Phase.Sparse.sparse_pair_test

