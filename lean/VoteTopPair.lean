import VoteFinite
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def Unique (p : Dist A) (i : A) := ∀ j, j ≠ i → p.val j < p.val i

omit [DecidableEq A] in
theorem Unique.leads {p : Dist A} {i : A} (h : Unique p i) : Leads p i := by
  intro j
  by_cases he : j = i
  · rw [he]
  exact (h j he).le

variable [Nonempty A]
open Votes.Small

theorem strict_leader (hn : 0 < n) (hm : MiddleTest (P A n))
    {d : ℝ} {p : Dist A} {i : A} (hw : Worst (P A n) d p i)
    (he : welfare (P A n) p < p.val i) : Unique p i := by
  have ht := transfers (A:=A) hn
  have hl := must_lead hn ht hm hw he
  obtain ⟨b,hb,hbi⟩ := smaller hn he
  intro a ha
  refine (hl a).lt_of_ne ?_
  intro heq
  have hlead : Leads p a := fun j => (hl j).trans_eq heq.symm
  obtain ⟨v,hv,hz,hneg⟩ := tied_direction ht hm hlead ha.symm hb hbi
  have h := stationary hw hv
  rw [sum_add_distrib,hz,mul_zero] at h
  linarith only [h,hneg]

def TopPair (R : Rule A n) (d : ℝ) :=
  ∀ (p : Dist A) (a b : A), Unique p a → b ≠ a → 0 < p.val b →
    (∀ j, j ≠ a → p.val j ≤ p.val b) →
    1 - law R p.val a + law R p.val b ≤ d * change R p (move b a) b

omit [Nonempty A] in
theorem response_bound {R : Rule A n} (ht : TransferSigns R)
    (p : Dist A) {a b : A} (hb : 0 < p.val b) (hl : p.val b < p.val a) :
    change R p (move b a) b ≤ change R p (move a b) a := by
  have hne : b ≠ a := fun e => hl.ne (congrArg p.val e)
  have hv := total_change R (move_tangent (hb.trans hl) hb)
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ _ (mem_erase.mpr
    ⟨hne,mem_univ b⟩ : b ∈ univ.erase a)] at hv
  have hle : ∑ j ∈ (univ.erase a).erase b, change R p (move a b) j ≤ 0 :=
    sum_nonpos fun j hj => ht.weak p a b hl.le j (mem_erase.mp (mem_erase.mp hj).2).1
  rw [reverse_change]
  linarith only [hv,hle]

omit [Nonempty A] in
theorem lead_contradiction {R : Rule A n} (ht : TransferSigns R)
    {d : ℝ} (hd : 0 ≤ d) (hD : TopPair R d)
    {p : Dist A} {a b : A} (hw : Worst R d p a)
    (ha : Unique p a) (hne : b ≠ a) (hb : 0 < p.val b)
    (hl : ∀ j, j ≠ a → p.val j ≤ p.val b) : False := by
  have hba := ha b hne
  have h₁ := (hD p a b ha hne hb hl).trans
    (mul_le_mul_of_nonneg_left (response_bound ht p hb hba) hd)
  have he := stationary_base hw (move_tangent (hb.trans hba) hb) a
  rw [move_payoff,show move a b a = 1 by simp [move,pure,hne]] at he
  have hp : 0 < ∑ j, (p.val j-p.val a) * change R p (move a b) j :=
    nonnegative_sum_positive (h:=b) (sum_at_leader p ha.leads
      (fun j hj => ht.weak p a b hba.le j hj))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hba) (ht.strict p a b hb hba))
  linarith only [he,hp,h₁]

theorem no_positive_leader (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d)
    (hD : TopPair (P A n) d) {p : Dist A} {a : A} (hw : Worst (P A n) d p a)
    (ha : Unique p a) (he : welfare (P A n) p < p.val a) : False := by
  obtain ⟨j,hj,hja⟩ := smaller hn he
  have hj' : j ∈ univ.erase a := mem_erase.mpr ⟨fun e => hja.ne (congrArg p.val e),mem_univ _⟩
  obtain ⟨b,hb,hmax⟩ := (univ.erase a).exists_max_image p.val ⟨j,hj'⟩
  exact lead_contradiction (transfers hn) hd hD hw ha (mem_erase.mp hb).1
    (hj.trans_le (hmax j hj')) (fun k hk => hmax k (mem_erase.mpr ⟨hk,mem_univ _⟩))

end Votes.Phase
#print axioms Votes.Phase.strict_leader
#print axioms Votes.Phase.no_positive_leader
