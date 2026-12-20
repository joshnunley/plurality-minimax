import VoteTrace
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small
variable {p : Dist A} {s : Finset A} {i a j : A}

theorem diagonal (p : Dist A) {i j : A} (he : p.val i = p.val j) :
    change (P A n) p (toward p i) i = change (P A n) p (toward p j) j := by
  let e := Equiv.swap i j
  have hq (k : A) : p.val (e k) = p.val k := by
    by_cases hi : k = i
    · subst k;simp [e,he]
    by_cases hj : k = j
    · subst k;simp [e,he]
    simp [e,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hw (k : A) : toward p j (e k) = toward p i k := by
    have hx : j = e k ↔ i = k := by
      have hm : e i = j := Equiv.swap_apply_left _ _
      exact (show j = e k ↔ e i = e k by rw [hm]).trans e.injective.eq_iff
    simp [toward,pure,hx,hq]
  unfold change
  refine Fintype.sum_equiv (label e) _ _ fun x => ?_
  have hf : (P A n (label e x)).val j = (P A n x).val i := by
    simpa only [e,Equiv.swap_apply_left] using plurality_label e x i
  rw [hf]
  apply congrArg (· * (P A n x).val i)
  refine sum_congr rfl fun k _ => ?_
  change _ = (∏ l ∈ univ.erase k,p.val (e (x l))) * toward p j (e (x k))
  simp only [hw,hq]

theorem average_move (hp : OnFace s p) (hs : ∀ j ∈ s, ∀ k ∈ s, p.val j = p.val k)
    (hi : i ∈ s) (ha : a ∈ s) (hia : i ≠ a) :
    change (P A (n+1)) p (toward p i) i =
      (1-p.val i) * change (P A (n+1)) p (move i a) i := by
  rw [change_toward, ←sum_subset (subset_univ s) (fun j _ hj => by rw [hp j hj,zero_mul]),
    ←sum_erase_add _ _ hi]
  have hzero : change (P A (n+1)) p (move i i) i = 0 := by rw [derivative_move,sub_self,mul_zero]
  rw [hzero,mul_zero,add_zero]
  have hv : ∑ j ∈ s.erase i, p.val j = 1-p.val i := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ hi,total_face hp]
  rw [←hv,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hji, hj'⟩ := mem_erase.mp hj
  have he := hs j hj' a ha
  have hx : added p n j i = added p n a i :=
    (added_mono p he.ge hji.symm).antisymm (added_mono p he.le hia)
  rw [derivative_move,derivative_move,hx]

theorem uniform_face (hp : OnFace s p) (hs : ∀ j ∈ s, ∀ k ∈ s, p.val j = p.val k)
    (hi : i ∈ s) (ha : a ∈ s) (hia : i ≠ a) :
    ((s.card:ℝ) - 1) * (cutoff A (n+1) / (size A - 1)) *
       change (P A (n+1)) p (move i a) i ≤ 1 := by
  have h := advantage_le (precompose (P A (n+1)) (redraw s p))
  rw [channel_diff hp hs] at h
  have hv : ∑ j ∈ s, change (P A (n+1)) p (toward p j) j =
      ∑ _j ∈ s, change (P A (n+1)) p (toward p i) i :=
    sum_congr rfl (fun j hj => diagonal p (hs j hj i hi))
  rw [hv,sum_const,nsmul_eq_mul,average_move hp hs hi ha hia, ←mul_assoc (s.card:ℝ),
    mul_sub,mul_one,flat_total hp hs hi] at h
  have hs' : 1 < size A := by unfold size; exact_mod_cast Fintype.one_lt_card
  have he : cutoff A (n+1) / (size A - 1) = u A / slope A (n+1) := by
    rw [cutoff,div_right_comm]
    apply congrArg (· / slope A (n+1))
    rw [div_eq_iff (sub_pos.mpr hs').ne']
    linarith only [size_u A]
  rw [he,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (slope_pos (Nat.succ_pos _))]
  linarith only [h]

end Votes.Phase
#print axioms Votes.Phase.uniform_face
