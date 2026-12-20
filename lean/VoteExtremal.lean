import VoteFaceDomain
import VoteFaceTrace
open Filter Topology
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small

/-- Polynomial response to a transfer, extended outside the simplex. -/
def transferAt (n : ℕ) (i a : A) (x : A → ℝ) :=
  (n+1:ℝ) * ∑ y : Sample A n, mass x y *
    ((plurality (addVote i y)).val i - (plurality (addVote a y)).val i)

theorem transfer_eq (p : Dist A) (i a : A) : transferAt n i a p.val =
    change (P A (n+1)) p (move i a) i := by
  rw [derivative_move]
  simp only [transferAt,added,mul_sub,sum_sub_distrib]

def LocalSign (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (p : Dist A) (s : Finset A) (i a : A), OnFace s p → i ∈ s → a ∈ s →
    0 < p.val i → p.val i < p.val a → (∀ j ∈ s, p.val i ≤ p.val j) → Leads p a →
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t => transferAt n i a (shift p (flatten s a) t)) d 0

def objective (n : ℕ) (i a : A) (r e : ℝ) (x : A → ℝ) :=
  r * transferAt n i a x + e * x i

variable {p : Dist A} {s : Finset A} {i a : A} {b r e : ℝ}

theorem best_donor (hp : Domain s i b p) (hb : 0 < b) (ha : a ∈ s)
    (hia : i ≠ a) (hr : 0 ≤ r) (e : ℝ) :
    ∃ (q : Dist A) (k : A), Domain s i b q ∧ k ∈ s ∧ i ≠ k ∧ Leads q k ∧
      ∀ z : Dist A, Domain s i b z → ∀ j ∈ s, i ≠ j →
        objective n i j r e z.val ≤ objective n i k r e q.val := by
  have hex (j : A) := domain_max hp (objective n i j r e)
    (by unfold objective transferAt mass;fun_prop)
  choose q hq hmax using hex
  obtain ⟨j,hj,hm⟩ := (s.erase i).exists_max_image (fun k => objective n i k r e (q k).val)
    ⟨a,mem_erase.mpr ⟨hia.symm,ha⟩⟩
  obtain ⟨k,hk,hkmax⟩ := (s.erase i).exists_max_image (q j).val ⟨j,hj⟩
  have hki := (mem_erase.mp hk).1.symm
  have hks := (mem_erase.mp hk).2
  have hl : Leads (q j) k := by
    intro l
    by_cases h : l ∈ s
    · by_cases he : l = i
      · subst l; exact (hq j).2.2 k hks
      exact hkmax l (mem_erase.mpr ⟨he,h⟩)
    rw [(hq j).1 l h]
    exact (hb.trans_le ((hq j).2.1.trans ((hq j).2.2 k hks))).le
  refine ⟨q j,k,hq j,hks,hki,hl,?_⟩
  intro z hz l hls hil
  refine ((hmax l z hz).trans (hm l (mem_erase.mpr ⟨hil.symm,hls⟩))).trans ?_
  unfold objective
  rw [transfer_eq,transfer_eq,derivative_move,derivative_move]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (added_mono (q j) (hl j) hki) _) (by positivity)) hr) _

theorem flatten_excludes (hl : LocalSign A n) (hp : Domain s i b p)
    (hb : 0 < b) (hi : i ∈ s) (ha : a ∈ s) (ht : Leads p a)
    (hpos : p.val i < p.val a) (hr : 0 ≤ r) (he : 0 < e)
    (hmax : ∀ z : Dist A, Domain s i b z →
      objective n i a r e z.val ≤ objective n i a r e p.val) : False := by
  obtain ⟨d,hd,hder⟩ := hl p s i a hp.1 hi ha (hb.trans_le hp.2.1) hpos hp.2.2 ht
  have hai : a ≠ i := fun h => hpos.ne (congrArg p.val h.symm)
  have hc := (hder.const_mul r).add ((shift_deriv p (flatten s a) i).const_mul e)
  have h1 : flatten s a i = 1 := by simp [flatten,hi,hai,pure]
  rw [h1,mul_one] at hc
  have hu := increase hc (add_pos_of_nonneg_of_pos (mul_nonneg hr hd) he)
  obtain ⟨t,ht',q,hq,hv⟩ := (hu.and (flatten_adm hp hb hi ha hpos)).exists
  have hx := hmax q hq
  rw [hv] at hx
  simp only [Pi.add_apply,shift_zero] at ht'
  exact ht'.not_ge hx

theorem from_local_sign (h : LocalSign A n) :
    MinimumBound (P A (n+1)) (cutoff A (n+1) / (size A - 1)) := by
  intro s p hp hpos a i hi ha hlt hmin
  have ham : a ∈ s := by
    by_contra hm
    exact ((hpos i hi).trans hlt).ne' (hp a hm)
  have hia : i ≠ a := fun e => hlt.ne (congrArg p.val e)
  let r := ((s.card:ℝ)-1)*(cutoff A (n+1)/(size A-1))
  have hr : 0 ≤ r := by
    have hu : 1 < size A := by unfold size; exact_mod_cast Fintype.one_lt_card
    have hv : 1 ≤ (s.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨i,hi⟩)
    exact mul_nonneg (sub_nonneg.mpr hv)
      (div_nonneg (cutoff_pos (Nat.succ_pos _)).le (sub_nonneg.mpr hu.le))
  rw [←transfer_eq]
  change r * transferAt n i a p.val ≤ 1
  by_contra! hbad
  let e := (r * transferAt n i a p.val - 1)/2
  have he : 0 < e := half_pos (sub_pos.mpr hbad)
  have hd : Domain s i (p.val i) p := ⟨hp,le_rfl,hmin⟩
  obtain ⟨q,k,hq,hk,hik,hkmax,hmax⟩ := best_donor (n:=n) hd (hpos i hi) ham hia hr e
  rcases (hkmax i).eq_or_lt with ht|ht
  · have hs : ∀ j ∈ s, ∀ l ∈ s, q.val j = q.val l := by
      intro j hj l hl
      exact ((hq.2.2 j hj).antisymm ((hkmax j).trans_eq ht.symm)).symm.trans
        ((hq.2.2 l hl).antisymm ((hkmax l).trans_eq ht.symm))
    have hu : r * transferAt n i k q.val ≤ 1 := by
      rw [transfer_eq]
      exact uniform_face hq.1 hs hi hk hik
    have hm := hmax p hd a ham hia
    unfold objective at hm
    have hev : r * transferAt n i a p.val = 1+2*e := by unfold e;ring
    linarith only [he,hev,hm,hu,mul_nonneg he.le (p.nn i),
      mul_le_mul_of_nonneg_left (dist_le_one q i) he.le]
  exact flatten_excludes h hq (hpos i hi) hi hk hkmax ht hr he (fun z hz => hmax z hz k hk hik)

end Votes.Phase
#print axioms Votes.Phase.from_local_sign
