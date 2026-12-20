import VoteForceTests

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

def value (w : A → ℝ) (i j : A) (n : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ u : Sample A n, mass w u * ((plurality u).val i * f (count u i) (count u j))

def entry (w : A → ℝ) (i j : A) (n k h : ℕ) :=
  (n.factorial:ℝ) * atom (w i) k * atom (w j) h *
    avg (fun t => lid k t h * ways w (rest i j).toList k t ((n:ℤ)-k-h))

theorem by_count (u : Sample A n) (hne : a ≠ b) (f : ℕ → ℕ → ℝ) :
    (plurality u).val b * f (count u b) (count u a) =
    ∑ k ∈ range (n+1), ∑ h ∈ range (n+1),
      avg (fun t => lid k t h * raw u b a k h t) * f k h := by
  have hv (j : A) : count u j ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
  rw [sum_eq_single_of_mem (count u b) (hv b)]
  · rw [sum_eq_single_of_mem (count u a) (hv a)]
    · rw [plurality_avg]
      congr 2
      funext t
      rw [priority,←mul_prod_erase _ _ (mem_erase.mpr ⟨hne,mem_univ a⟩)]
      simp [raw,pin,outside,rest]
    intro h _ hh
    simp [raw,pin,Ne.symm hh,avg]
  intro k _ hk
  simp [raw,pin,Ne.symm hk,avg]

theorem by_entries (w : A → ℝ) (hne : a ≠ b) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    value w b a n f = ∑ k ∈ range (n+1), ∑ h ∈ range (n+1), entry w b a n k h * f k h := by
  unfold value
  simp_rw [by_count _ hne,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp_rw [←mul_assoc,←sum_mul]
  exact congrArg (· * f k h) (raw_mix (p:=w) (q:=w) (fun _ _ => rfl) hne n k h (lid_cont k h))

theorem law_scale (p : Dist A) (a b : A) (n : ℕ) (r : ℝ) :
    value (fun i => r * p.val i) b a n (fun _ _ => 1) =
    r^n * law (P A n) p.val b := by
  simp only [value,law,mass,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_one,
    mul_sum,mul_assoc]

theorem score_scale (p : Dist A) (a b : A) (n : ℕ) (r : ℝ) :
    value (fun i => r * p.val i) b a n
      (fun k h => r*p.val a * (k:ℝ) - r*p.val b*h) =
    r^n * r * p.val b * p.val a * change (P A n) p (move b a) b := by
  unfold value change
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hm : mass (fun i => r * p.val i) u = r^n * mass p.val u := by
    rw [mass,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mass]
  rw [hm]
  have hx := scaled_tilt p b a u
  unfold gapWeight tilt at hx
  unfold P
  linarith only [congrArg (fun t : ℝ => r^n * r * (plurality u).val b * t) hx]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.by_entries
#print axioms Votes.Phase.Table.score_scale

