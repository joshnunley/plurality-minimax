import VoteTriple
import VoteCertificate

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

omit [DecidableEq A] in
theorem spread (p : Dist A) :
    ∑ i, (p.val i - u A) ^ 2 = squares p - u A := by
  have he (i : A) : (p.val i - u A) ^ 2 =
      p.val i ^ 2 - (2 * u A) * p.val i + u A * (uniform A).val i := by
    simp only [uniform]; ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, p.total, Dist.total]
  unfold squares
  ring

omit [DecidableEq A] in
theorem spread_single (p : Dist A) (i : A) :
    (p.val i - u A) ^ 2 ≤ squares p - u A := by
  rw [← spread p]
  exact single_le_sum (f := fun j => (p.val j - u A) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

omit [DecidableEq A] in
theorem spread_nonneg (p : Dist A) : u A ≤ squares p := by
  rw [← sub_nonneg, ← spread p]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq A] [Nonempty A] in
theorem squares_le {p : Dist A} {a : A} (ha : Leads p a) : squares p ≤ p.val a := by
  calc
    _ ≤ ∑ j, p.val j * p.val a :=
      sum_le_sum fun j _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (ha j) (p.nn j)
    _ = _ := by rw [← sum_mul, p.total, one_mul]

theorem three_welfare (p : Dist A) :
    welfare (plurality (n := 3)) p = squares p + ∑ j, p.val j * (p.val j - squares p) ^ 2 := by
  have he (i : A) : p.val i * law (plurality (n := 3)) p.val i =
      p.val i ^ 2 + p.val i * (p.val i - squares p) ^ 2 +
        (squares p * p.val i ^ 2 - (squares p) ^ 2 * p.val i) := by
    rw [three_law]; ring
  unfold welfare
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, p.total]
  unfold squares
  ring

theorem three_ge (p : Dist A) : squares p ≤ welfare (plurality (n := 3)) p := by
  rw [three_welfare]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (p.nn i) (sq_nonneg _))

variable [Nontrivial A]

theorem tiny (hn : 0 < n)
    (hl : ∀ (p : Dist A) (i : A), law (plurality (n := n)) p.val i = p.val i) :
    TwoRegimes A n 1 := by
  have hf : Bounds (plurality (A := A) (n := n)) 1 (bench A 1) := by
    intro p i
    simp only [risk, hl, bench, ← sq]
    have hs := spread_nonneg p
    unfold squares at hs
    linarith
  apply assemble hn hf
  intro d hd hc S B hb p i
  obtain ⟨a, _, ha⟩ := univ.exists_max_image p.val univ_nonempty
  have he := lead_bound hd hb p a (fun j => ha j (mem_univ j))
  apply le_trans _ he
  simp only [risk, hl]
  linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (ha i (mem_univ i)))]

theorem one : TwoRegimes A 1 1 := tiny (by decide) one_law

theorem two : TwoRegimes A 2 1 := tiny (by decide) two_law

end Votes

#print axioms Votes.one
#print axioms Votes.two
