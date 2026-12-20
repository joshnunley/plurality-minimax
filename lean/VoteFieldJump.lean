import VoteFieldMoments

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Votes.Caps


/- Simultaneously lowering all rival caps by a whole number of levels.
The fractional boundary at the upper end implements uniform tie breaking. -/
omit [Fintype A] [DecidableEq A] [Nontrivial A] in
theorem caps_many (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (S : List A)
    {b k l : ℕ} {x y : ℤ} {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hkl : k ≤ l) (hxy : y ≤ x) :
    ways w S k 1 x * ways w S (l+(b+1)) r y ≤
    ways w S (k+(b+1)) r x * ways w S l 1 y := by
  have ho : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  induction b generalizing k l with
  | zero => exact ways_jump hw ho hr (Or.inr rfl) hkl hxy S
  | succ b ih =>
    rw [show l+(b+1+1) = l+1+(b+1) by omega,
      show k+(b+1+1) = k+1+(b+1) by omega]
    exact ratio_chain ((ways_good hw ho S k).nn x)
      ((ways_good hw ho S l).nn y) ((ways_good hw hr S _).nn x)
      ((ways_le hw ho ho (show Before k 1 (k+1) 1 from Or.inl (by omega)) S).mono x)
      (ways_jump hw ho ho (show Jump 1 1 1 from Or.inr rfl) hkl hxy S)
      (ih (Nat.succ_le_succ hkl))

omit [Fintype A] [DecidableEq A] [Nontrivial A] in
theorem caps_average (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (S : List A)
    {b k l n : ℕ} (hb : b < k) (hkl : k ≤ l) :
    ways w S (k-(b+1)) 1 ((n:ℤ)-k) * Caps.avg (fun r => ways w S l r ((n:ℤ)-l)) ≤
    ways w S (l-(b+1)) 1 ((n:ℤ)-l) * Caps.avg (fun r => ways w S k r ((n:ℤ)-k)) := by
  rw [←avg_left,←avg_left]
  refine Caps.avg_le (continuous_const.mul (ways_cont _ _ _ _))
    (continuous_const.mul (ways_cont _ _ _ _)) ?_
  intro r hr
  have hh := caps_many w hw S (b:=b) (k:=k-(b+1)) (l:=l-(b+1))
    (y:=(n:ℤ)-l) (x:=(n:ℤ)-k) hr (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : b+1 ≤ l),Nat.sub_add_cancel hb] at hh
  exact hh.trans_eq (mul_comm _ _)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.caps_many
#print axioms Votes.Phase.Sparse.caps_average

