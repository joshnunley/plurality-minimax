import VoteMax
import VoteNecessary
import VoteNoise

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-! A global optimality certificate based on two scalar inequalities.
Unlike the local analysis, this certificate is only a sufficient test. -/

def welfare (R : Rule A n) (p : Dist A) := ∑ j, p.val j * law R p.val j

theorem determinant_test {v w q r t d c : ℝ} (hd : d ≤ c) (hqr : q ≤ r)
    (hc : v - c * q ≤ 0) (hdet : r * v ≤ q * w)
    (ht : 0 ≤ t) (hw : w - d * r ≤ t) : v - d * q ≤ t := by
  by_cases hp : q ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) hp]
  have hq := lt_of_not_ge hp
  by_contra! h
  have he : q * t < q * (v - d * q) := mul_lt_mul_of_pos_left h hq
  have hf : q * (v - d * q) ≤ r * (v - d * q) :=
    mul_le_mul_of_nonneg_right hqr (ht.trans h.le)
  have hg : q * (w - d * r) ≤ q * t := mul_le_mul_of_nonneg_left hw hq.le
  linarith

variable [Nonempty A]

def Determinants (R : Rule A n) :=
  ∀ (p : Dist A) (a : A), Leads p a → ∀ i,
    law R p.val i ≤ law R p.val a ∧
    (law R p.val a - u A) * (p.val i - welfare R p) ≤
      (law R p.val i - u A) * (p.val a - welfare R p)

omit [DecidableEq A] [Nonempty A] in
theorem excess (R : Rule A n) (p : Dist A) (d : ℝ) (i : A) :
    risk R p.val d i - bench A d =
      p.val i - welfare R p - d * (law R p.val i - u A) := by
  unfold risk welfare bench
  ring

theorem det_minimax {c d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c)
    (hcut : Bounds (plurality (n := n) (A := A)) c (bench A c))
    (hdet : Determinants (plurality (n := n) (A := A))) :
    Minimax (plurality (n := n) (A := A)) d := by
  intro S B hb p i
  obtain ⟨a, _, ha⟩ := univ.exists_max_image p.val univ_nonempty
  have hl : Leads p a := fun j => ha j (mem_univ j)
  obtain ⟨h₁,h₂⟩ := hdet p a hl i
  have hi := sub_nonpos.mpr (hcut p i)
  have hw := sub_le_sub (lead_bound hd hb p a hl) (le_refl (bench A d))
  rw [excess] at hi hw
  have ht := determinant_test hc (sub_le_sub h₁ le_rfl) hi h₂
    (sub_nonneg.mpr (benchmark hb)) hw
  rw [← excess] at ht
  linarith only [ht]

variable [Nontrivial A]

/-- The complete two-regime decision theorem, stated in terms of bounds so
it quantifies over the risks of every competitor, independently of attainment. -/
structure TwoRegimes (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (n : ℕ) (c : ℝ) : Prop where
  exact_cutoff : cutoff A n = c
  minimax : ∀ d : ℝ, 0 ≤ d → d ≤ c → Minimax (plurality (n := n) (A := A)) d
  below : ∀ d : ℝ, 0 ≤ d → d < c → ∀ R : Rule A n, ¬ Bounds R d (bench A d)
  equality : Bounds (plurality (A := A) (n := n)) c (bench A c)
  rigid : ∀ R : Rule A n, Bounds R c (bench A c) → top R
  above : ∀ d : ℝ, c ≤ d → ∃ ha : 0 ≤ c / d, ∃ hb : c / d ≤ 1,
    let R := precompose (plurality (n := n) (A := A)) (replace (c / d) ha hb)
    Bounds R d (bench A d) ∧ Minimax R d
  strict : ∀ d : ℝ, c < d → ¬ Bounds (plurality (A := A) (n := n)) d (bench A d)

theorem assemble (hn : 0 < n) {c : ℝ}
    (hf : Bounds (plurality (A := A) (n := n)) c (bench A c))
    (hm : ∀ d, 0 ≤ d → d ≤ c → Minimax (plurality (A := A) (n := n)) d) :
    TwoRegimes A n c := by
  have he := top_only_at_cutoff hn plurality_top hf
  subst c
  exact {
    exact_cutoff := rfl
    minimax := hm
    below := fun _ hd h _ hb => h.not_ge (cutoff_lower hn hd hb)
    equality := hf
    rigid := fun _ => rigidity hn
    above := fun _ hd => above (cutoff_pos hn) hd hf
    strict := fun _ hd hb => hd.ne (top_only_at_cutoff hn plurality_top hb).symm }

theorem det_certificate (hn : 0 < n) {c : ℝ}
    (hf : Bounds (plurality (A := A) (n := n)) c (bench A c))
    (hdet : Determinants (plurality (n := n) (A := A))) : TwoRegimes A n c :=
  assemble hn hf (fun _ hd hc => det_minimax hd hc hf hdet)

end Votes

#print axioms Votes.det_certificate
