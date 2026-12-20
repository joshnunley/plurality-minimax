import VotePackTransfer

open Finset Function
noncomputable section
namespace Votes.Phase.Pack
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}

def thin (p : Dist A) (b : A) : Finset A :=
  univ.filter fun j => 0 < p.val j ∧ p.val j < p.val b

omit [DecidableEq A] [Nontrivial A] in
theorem thin_iff {j : A} : j ∈ thin p b ↔ 0 < p.val j ∧ p.val j < p.val b := by
  simp [thin]

def second (p : Dist A) (a b : A) := ∀ j, j ≠ a → p.val j ≤ p.val b

omit [DecidableEq A] [Nontrivial A] in
theorem ordered_pair (hc : 1 < (thin p b).card) :
    ∃ c ∈ thin p b, ∃ e ∈ thin p b, c ≠ e ∧ p.val e ≤ p.val c := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hc
  rcases le_total (p.val i) (p.val j) with h | h
  · exact ⟨j,hj,i,hi,hne.symm,h⟩
  exact ⟨i,hi,j,hj,hne,h⟩

theorem step (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hb : 0 < p.val b) (hab : p.val b < p.val a) (hl : second p a b)
    (hc : 1 < (thin p b).card) :
    ∃ q : Dist A, q.val a = p.val a ∧ q.val b = p.val b ∧ second q a b ∧
      (thin q b).card < (thin p b).card ∧ bound n a b d q.val ≤ bound n a b d p.val := by
  obtain ⟨i,hi,j,hj,hne,hord⟩ := ordered_pair hc
  obtain ⟨_,hib⟩ := thin_iff.mp hi
  obtain ⟨hjp,hjb⟩ := thin_iff.mp hj
  have hai : a ≠ i := fun he => (hib.trans hab).ne (congrArg p.val he.symm)
  have haj : a ≠ j := fun he => (hjb.trans hab).ne (congrArg p.val he.symm)
  have hbi : b ≠ i := fun he => hib.ne (congrArg p.val he.symm)
  have hbj : b ≠ j := fun he => hjb.ne (congrArg p.val he.symm)
  let t := min (p.val b - p.val i) (p.val j)
  have ht : 0 ≤ t := le_min (sub_nonneg.mpr hib.le) hjp.le
  have hu : t ≤ p.val j := min_le_right _ _
  have hv : p.val i + t ≤ p.val b := by linarith only [show t ≤ p.val b - p.val i from min_le_left _ _]
  let q := push p hne ht hu
  obtain ⟨h₁,h₂,h₃⟩ := push_eq hne ht hu
  change q.val i = _ at h₁
  change q.val j = _ at h₂
  change ∀ k, k ≠ i → k ≠ j → q.val k = p.val k at h₃
  have hq := h₃ _ hbi hbj
  refine ⟨q,h₃ _ hai haj,hq,?_,card_lt_card ?_,
    push_bound n hne hbi hbj hai haj hord hb hab hd ht hu⟩
  · intro k hk
    rw [hq]
    by_cases h : k = i
    · rwa [h,h₁]
    by_cases h' : k = j
    · rw [h',h₂]
      linarith only [hjb,ht]
    rw [h₃ k h h']
    exact hl k hk
  constructor
  · intro k hk
    by_cases h : k = i
    · rwa [h]
    by_cases h' : k = j
    · rwa [h']
    rwa [thin_iff,h₃ k h h',hq,←thin_iff] at hk
  intro hsub
  have hx := (thin_iff.mp (hsub hi)).2
  have hy := (thin_iff.mp (hsub hj)).1
  rw [h₁,hq] at hx
  rw [h₂] at hy
  rcases min_choice (p.val b - p.val i) (p.val j) with he|he
  · unfold t at hx
    rw [he] at hx
    linarith
  unfold t at hy
  rw [he] at hy
  linarith

end Votes.Phase.Pack
#print axioms Votes.Phase.Pack.step

