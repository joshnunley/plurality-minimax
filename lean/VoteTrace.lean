import VoteFinite
open Filter Topology
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

open Votes.Small

variable {p : Dist A} {s : Finset A} {i a : A}
omit [DecidableEq A] [Nonempty A] in
theorem flat_total (hp : OnFace s p) (hs : ∀ j ∈ s, ∀ k ∈ s, p.val j = p.val k)
    (hi : i ∈ s) : (s.card:ℝ) * p.val i = 1 := by
  have he : ∑ j ∈ s, p.val j = ∑ _j ∈ s, p.val i := sum_congr rfl
    (fun j hj => hs j hj i hi)
  rwa [total_face hp,sum_const,nsmul_eq_mul,eq_comm] at he

def redraw (s : Finset A) (p : Dist A) (i : A) :=
  if i ∈ s then pure i else p

theorem redraw_unif (hp : OnFace s p) (hs : ∀ j ∈ s, ∀ k ∈ s, p.val j = p.val k)
    (b : A) : ∑ j, u A * (redraw s p j).val b = p.val b := by
  have hz : ∑ j ∈ s, ((pure j).val b - p.val b) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    by_cases hb : b ∈ s
    · rw [flat_total hp hs hb];simp [pure,hb]
    simp [pure,hb,hp b hb]
  have ht : ∑ j, ((redraw s p j).val b - p.val b) = 0 := by
    rw [←sum_subset (subset_univ s) (f:=fun j => (redraw s p j).val b - p.val b)
      (fun j _ hj => by simp [redraw,hj])]
    exact (sum_congr rfl (fun j hj => by rw [redraw,if_pos hj])).trans hz
  rw [sum_sub_distrib, sub_eq_zero,sum_const,nsmul_eq_mul] at ht
  rw [←mul_sum,ht,←mul_assoc,mul_comm (u A)]
  exact congrArg (· * p.val b) (size_u A) |>.trans (one_mul _)

theorem channel_diff (hp : OnFace s p) (hs : ∀ j ∈ s, ∀ k ∈ s, p.val j = p.val k)
    (R : Rule A n) :
    advantage (precompose R (redraw s p)) = u A * ∑ j ∈ s, change R p (toward p j) j := by
  let K := redraw s p
  let v := fun j b => (K j).val b - p.val b
  have he : response (precompose R K) =ᶠ[𝓝 0]
      (fun t => u A * ∑ j, law R (shift p (v j) t) j) := by
    filter_upwards [lead_valid (A:=A)] with t ht
    unfold response
    refine congrArg (u A * ·) (sum_congr rfl fun j _ => ?_)
    let r : Dist A := ⟨_,ht j,lead_total j t⟩
    rw [show law (precompose R K) (lead j t) j = _ from channel_law R K r j]
    suffices h : (channel K r).val = shift p (v j) t by rw [h]
    funext b
    change ∑ l, lead j t l * (K l).val b = _
    have h' : ∑ l, u A * (K l).val b = _ := redraw_unif hp hs b
    simp only [lead,add_mul,mul_assoc,sub_mul,sum_add_distrib,←mul_sum,sum_sub_distrib] at h' ⊢
    simp [pure,ite_mul,h',shift,v]
  have hd := (HasDerivAt.fun_sum (u:=univ)
    (A:=fun j t => law R (shift p (v j) t) j) (fun j _ => law_deriv R p (v j) j)).const_mul (u A)
  have hc := (response_deriv (precompose R K)).unique (hd.congr_of_eventuallyEq he)
  rw [hc]
  apply congrArg (u A * ·)
  rw [←sum_subset (subset_univ s) (f:=fun j => change R p (v j) j)
    (fun j _ hj => by simp [v,K,redraw,hj,change])]
  exact sum_congr rfl fun j hj => by simp [v,K,redraw,hj]; rfl

end Votes.Phase
#print axioms Votes.Phase.channel_diff
