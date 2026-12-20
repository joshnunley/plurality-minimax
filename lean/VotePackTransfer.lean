import VotePackOrder

open Finset Function
noncomputable section
namespace Votes.Phase.Pack
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}

def bound (n : ℕ) (a b : A) (d : ℝ) (z : A → ℝ) :=
  d * transferAt n b a z + (law (P A (n+1)) z a - law (P A (n+1)) z b)

theorem bound_decreasing (n : ℕ)
    (hbc : b ≠ c) (hbe : b ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (h : p.val e ≤ p.val c) (hb : 0 < p.val b) (hab : p.val b < p.val a)
    {d : ℝ} (hd : 0 ≤ d) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (fun t => bound n a b d (shift p (move c e) t)) z 0 := by
  have hx := mixed_deriv (n:=n+1) p b (move b a) (move c e)
  simp_rw [partial_eq] at hx
  refine ⟨_,?_,(hx.const_mul d).add ((law_deriv (P A (n+1)) p (move c e) a).sub
    (law_deriv (P A (n+1)) p (move c e) b))⟩
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd (mixed_nonpos hbc hbe hac hae h hb hab.le))
    (sub_nonpos.mpr (changes hbc hbe hac hae h hb hab))

def push (p : Dist A) {c e : A} (hne : c ≠ e) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ p.val e) : Dist A where
  val := shift p (move c e) t
  nn j := by
    by_cases hj : j = e
    · subst j;simp [shift,move,pure,hne];linarith
    simp only [shift,move,pure,if_neg (Ne.symm hj),sub_zero]
    exact add_nonneg (p.nn j) (mul_nonneg ht (by split <;> norm_num))
  total := by
    simp only [shift,sum_add_distrib,←mul_sum,move,sum_sub_distrib,Dist.total,sub_self,mul_zero,
      add_zero]

omit [Nontrivial A] in
theorem push_eq {t : ℝ} (hne : c ≠ e) (ht : 0 ≤ t) (hu : t ≤ p.val e) :
    (push p hne ht hu).val c = p.val c + t ∧
    (push p hne ht hu).val e = p.val e - t ∧
    ∀ j, j ≠ c → j ≠ e → (push p hne ht hu).val j = p.val j := by
  simp [push,shift,move,pure,hne,hne.symm,sub_eq_add_neg]
  intro j h₁ h₂
  simp [Ne.symm h₁,Ne.symm h₂]

omit [DecidableEq A] [Nontrivial A] in
theorem transport {v : A → ℝ} {F : (A → ℝ) → ℝ}
    {q : Dist A} {z t : ℝ} (he : q.val = shift p v t)
    (h : HasDerivAt (fun s => F (shift q v s)) z 0) :
    HasDerivAt (fun s => F (shift p v s)) z t := by
  have h' := HasDerivAt.comp t (h:=fun s : ℝ => s-t)
    (show HasDerivAt (fun s => F (shift q v s)) z (t-t) by rwa [sub_self])
    ((hasDerivAt_id' t).sub_const t)
  have hh : (fun s => F (shift q v s)) ∘ (fun s : ℝ => s-t) = fun s => F (shift p v s) := by
    funext s
    rw [comp_apply]
    congr 1
    funext j
    simp only [shift,he]
    ring
  rwa [hh,mul_one] at h'

theorem push_bound (n : ℕ) (hne : c ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (h : p.val e ≤ p.val c) (hb : 0 < p.val b) (hab : p.val b < p.val a)
    {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : t ≤ p.val e) :
    bound n a b d (push p hne ht hu).val ≤ bound n a b d p.val := by
  let F := fun s => bound n a b d (shift p (move c e) s)
  have hv (s : ℝ) (hs : s ∈ Set.Icc 0 t) : ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt F z s := by
    let q := push p hne hs.1 (hs.2.trans hu)
    obtain ⟨h₁,h₂,h₃⟩ := push_eq hne hs.1 (hs.2.trans hu)
    obtain ⟨z,hz,hd'⟩ := bound_decreasing (p:=q) n hbc hbe hac hae
      (by rw [h₁,h₂]; linarith [hs.1]) (by rwa [h₃ _ hbc hbe])
      (by rwa [h₃ _ hbc hbe,h₃ _ hac hae]) hd
    exact ⟨z,hz,transport (F:=bound n a b d) (q:=q) rfl hd'⟩
  have hm : AntitoneOn F (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hv s hs).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun s hs => (hv s (interior_subset hs)).choose_spec.2.differentiableAt.differentiableWithinAt
    intro s hs
    obtain ⟨z,hz,hd'⟩ := hv s (interior_subset hs)
    rwa [hd'.deriv]
  have hx := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  unfold F at hx
  rw [shift_zero] at hx
  exact hx

end Votes.Phase.Pack
#print axioms Votes.Phase.Pack.push_bound

