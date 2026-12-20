import VoteMinor
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Interval

open Finset Function
noncomputable section
namespace Votes.Caps

def conv (f g : Row) : Row := fun n => ∑ᶠ i : ℤ, f i * g (n-i)

def Short (f : Row) := ∃ s : Finset ℤ, ∀ i, f i ≠ 0 → i ∈ s

variable {f g h : Row} {s : Finset ℤ}

theorem conv_eq (hf : ∀ i, f i ≠ 0 → i ∈ s) (g : Row) (n : ℤ) :
    conv f g n = ∑ i ∈ s, f i * g (n-i) := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact hf x (left_ne_zero_of_mul (show f x * g (n-x) ≠ 0 from hx))

theorem conv_comm (f g : Row) : conv f g = conv g f := by
  funext n
  rw [conv, conv, ← finsum_comp_equiv (Equiv.subLeft n) (f:=fun i => g i * f (n-i))]
  apply congrArg finsum
  funext i
  change f i * g (n-i) = g (n-i) * f (n-(n-i))
  rw [sub_sub_cancel, mul_comm]

theorem Short.conv (hf : Short f) (hg : Short g) : Short (conv f g) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨(s ×ˢ t).image (fun p => p.1+p.2), ?_⟩
  intro n hn
  rw [conv_eq hs] at hn
  by_contra h
  apply hn
  refine sum_eq_zero fun i hi => ?_
  by_contra hh
  exact h (mem_image.mpr ⟨(i,n-i),mem_product.mpr ⟨hi,ht _ (right_ne_zero_of_mul hh)⟩,by dsimp;omega⟩)

theorem conv_nn (hs : Short f) (hf : Nonneg f) (hg : Nonneg g) : Nonneg (conv f g) := by
  intro n
  obtain ⟨s,h⟩ := hs
  rw [conv_eq h]
  exact sum_nonneg fun i _ => mul_nonneg (hf i) (hg _)

theorem conv_mono (hf : Short f) (hg : Short g) (he : ∀ i, f i ≤ g i)
    (hh : Nonneg h) (n : ℤ) : conv f h n ≤ conv g h n := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  have ha : ∀ i, f i ≠ 0 → i ∈ s ∪ t := fun i hi => mem_union_left _ (hs i hi)
  have hb : ∀ i, g i ≠ 0 → i ∈ s ∪ t := fun i hi => mem_union_right _ (ht i hi)
  rw [conv_eq ha,conv_eq hb]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he _) (hh _)

theorem Below.conv_right (hfg : Below f g) (hf : Short f) (hg : Short g) (hh : Shape h) :
    Below (conv f h) (conv g h) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  have ha : ∀ i, f i ≠ 0 → i ∈ s ∪ t := fun i hi => mem_union_left _ (hs i hi)
  have hb : ∀ i, g i ≠ 0 → i ∈ s ∪ t := fun i hi => mem_union_right _ (ht i hi)
  intro a b hab
  rw [conv_eq ha,conv_eq hb,conv_eq ha,conv_eq hb]
  refine minor (fun i _ j _ hij => hfg i j hij) ?_
  intro i _ j _ hij
  exact hh (a-j) (a-i) (b-j) (b-i) (by omega) (by omega) (by omega)

theorem Shape.convolve (hf : Shape f) (hg : Shape g) (hs : Short f) : Shape (conv f g) := by
  intro a b c d hab hac he
  let h : Row := fun i => f (i-(b-a))
  have hr : Below f h := by
    intro i j hij
    rw [mul_comm, mul_comm (f i)]
    exact hf (i-(b-a)) (j-(b-a)) i j (by omega) (by omega) (by omega)
  have hh : Short h := by
    obtain ⟨s,hf'⟩ := hs
    exact ⟨s.image (·+(b-a)),fun i hi => mem_image.mpr
      ⟨i-(b-a),hf' _ hi,by omega⟩⟩
  have hx (n : ℤ) : conv h g n = conv f g (n-(b-a)) := by
    rw [conv_comm, conv_comm f,conv,conv]
    apply congrArg finsum
    funext i
    dsimp [h]
    rw [show n-i-(b-a) = n-(b-a)-i by omega]
  have hl := hr.conv_right hs hh hg b d (by omega)
  rw [hx,hx,show b-(b-a)=a by omega,show d-(b-a)=c by omega,mul_comm] at hl
  exact hl

end Votes.Caps
#print axioms Votes.Caps.Shape.convolve

