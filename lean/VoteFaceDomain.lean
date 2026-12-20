import VoteFinite
open Filter Topology
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

open Votes.Small
def Domain (s : Finset A) (i : A) (b : ℝ) (p : Dist A) :=
  OnFace s p ∧ b ≤ p.val i ∧ ∀ j ∈ s, p.val i ≤ p.val j

def flatten (s : Finset A) (a j : A) :=
  (if j ∈ s then (1:ℝ) else 0) - (s.card:ℝ) * (pure a).val j

variable {p : Dist A} {s : Finset A} {i a : A} {b : ℝ}
omit [DecidableEq A] in
theorem domain_max (hp : Domain s i b p) (f : (A → ℝ) → ℝ) (hc : Continuous f) :
    ∃ q : Dist A, Domain s i b q ∧ ∀ z : Dist A, Domain s i b z → f z.val ≤ f q.val := by
  let F := {y : A → ℝ | ∀ j : {a // a ∉ s}, y j = 0}
  let H := {y : A → ℝ | ∀ j : {a // a ∈ s}, y i ≤ y j}
  let G := {y : A → ℝ | b ≤ y i}
  let K := ((stdSimplex ℝ A ∩ F) ∩ H) ∩ G
  have hf : IsClosed F := by
    unfold F
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_apply j.val) continuous_const
  have hh : IsClosed H := by
    unfold H
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply _) (continuous_apply j.val)
  have hg : IsClosed G := isClosed_le continuous_const (continuous_apply i)
  have hk : IsCompact K :=
    (((isCompact_stdSimplex ℝ A).inter_right hf).inter_right hh).inter_right hg
  have hv (z : Dist A) (hz : Domain s i b z) : z.val ∈ K :=
    ⟨⟨⟨⟨z.nn,z.total⟩,fun j => hz.1 j j.property⟩,fun j => hz.2.2 j j.property⟩,hz.2.1⟩
  obtain ⟨y,hy,h⟩ := hk.exists_isMaxOn ⟨_, hv p hp⟩ hc.continuousOn
  exact ⟨⟨y,hy.1.1.1.1,hy.1.1.1.2⟩,
    ⟨fun j hj => hy.1.1.2 ⟨j,hj⟩,hy.2,fun j hj => hy.1.2 ⟨j,hj⟩⟩,
    fun z hz => h (hv z hz)⟩

theorem flatten_adm (hp : Domain s i b p) (hb : 0 < b) (hi : i ∈ s) (ha : a ∈ s)
    (hlt : p.val i < p.val a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ q : Dist A, Domain s i b q ∧ q.val = shift p (flatten s a) t := by
  have hai : a ≠ i := fun h => hlt.ne (congrArg p.val h.symm)
  have hv : Tangent p (flatten s a) := by
    constructor
    · simp only [flatten,sum_sub_distrib,←mul_sum,Dist.total]
      simp
    intro j hj
    have hn : j ∉ s := fun h => (hb.trans_le (hp.2.1.trans (hp.2.2 j h))).ne' hj
    have hne : a ≠ j := fun h => hn (h ▸ ha)
    simp [flatten,pure,hn,hne]
  have hgap : ∀ᶠ t in 𝓝 (0:ℝ), shift p (flatten s a) t i < shift p (flatten s a) t a :=
    (isOpen_lt (by unfold shift; fun_prop : Continuous fun t => shift p (flatten s a) t i)
      (by unfold shift; fun_prop : Continuous fun t => shift p (flatten s a) t a)).eventually_mem
        (by simpa [shift_zero] using hlt)
  have hright : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hright,(hgap.and (shift_valid hv)).filter_mono nhdsWithin_le_nhds] with t ht hx
  have he : shift p (flatten s a) t i = p.val i + t := by simp [shift,flatten,hi,pure,hai]
  refine ⟨⟨_,hx.2,shift_total hv t⟩,⟨?_,?_,?_⟩,rfl⟩
  · intro j hj
    change shift p (flatten s a) t j = 0
    simp [shift,hv.support j (hp.1 j hj),hp.1 j hj]
  · exact hp.2.1.trans ((le_add_of_nonneg_right ht.le).trans_eq he.symm)
  intro j hj
  change shift p (flatten s a) t i ≤ shift p (flatten s a) t j
  by_cases e : a = j
  · subst j; exact hx.1.le
  rw [he]
  simpa [shift,flatten,hj,pure,e] using add_le_add (hp.2.2 j hj) (le_refl t)

end Votes.Phase
#print axioms Votes.Phase.flatten_adm
