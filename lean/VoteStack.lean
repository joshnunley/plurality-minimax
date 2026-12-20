import VoteJump

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {t s : ℝ} {k l b : ℕ} {f g : Row}

def unitRow : Row := fun n => if n = 0 then 1 else 0

theorem unit_good : Regular unitRow := by
  constructor
  · intro i;unfold unitRow;split <;> simp
  · refine ⟨{0},fun i hi => ?_⟩
    simpa [unitRow] using hi
  · intro a b c d hab hac he
    simp only [unitRow]
    split_ifs <;> first | omega | norm_num

def stack (p : A → ℝ) (k : ℕ) (t : ℝ) (S : List A) (f : Row) : Row :=
  S.foldr (fun a h => conv (box (p a) k t) h) f

def ways (p : A → ℝ) (S : List A) (k : ℕ) (t : ℝ) := stack p k t S unitRow

@[simp] theorem stack_nil (p : A → ℝ) (k : ℕ) (t : ℝ) (f : Row) :
    stack p k t [] f = f := rfl

theorem stack_cons (p : A → ℝ) (k : ℕ) (t : ℝ) (S : List A) (f : Row) (a : A) :
    stack p k t (a :: S) f = conv (box (p a) k t) (stack p k t S f) := rfl

theorem stack_good (hp : ∀ a, 0 ≤ p a) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ)
    (S : List A) (hf : Regular f) : Regular (stack p k t S f) := by
  induction S with
  | nil => exact hf
  | cons a S ih => exact (box_good (hp a) ht k).combine ih

theorem stack_le (hp : ∀ a, 0 ≤ p a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Before k t l s) (S : List A) (hf : Regular f) (hg : Regular g) (hfg : Lower f g) :
    Lower (stack p k t S f) (stack p l s S g) := by
  induction S with
  | nil => exact hfg
  | cons a S ih =>
    exact (box_lower (hp a) ht hs h).combine (box_good (hp a) ht k) (box_good (hp a) hs l)
      (stack_good hp ht k S hf) (stack_good hp hs l S hg) ih

theorem stack_pass (p : A → ℝ) (k : ℕ) (t : ℝ) (S : List A) (hf : Short f) (g : Row) :
    stack p k t S (conv f g) = conv f (stack p k t S g) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [stack_cons,ih,stack_cons,conv_exchange (box_short _ _ _) hf]

theorem ways_good (hp : ∀ a, 0 ≤ p a) (ht : t ∈ Set.Icc (0:ℝ) 1) (S : List A) (k : ℕ) :
    Regular (ways p S k t) := stack_good hp ht k S unit_good

theorem ways_le (hp : ∀ a, 0 ≤ p a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Before k t l s) (S : List A) : Lower (ways p S k t) (ways p S l s) :=
  stack_le hp ht hs h S unit_good unit_good (Lower.refl unitRow)

theorem ways_perm (p : A → ℝ) (k : ℕ) (t : ℝ) {S T : List A} (h : S.Perm T) :
    ways p S k t = ways p T k t := by
  unfold ways
  induction h with
  | nil => rfl
  | cons a _ ih => rw [stack_cons,stack_cons,ih]
  | swap a b S => exact conv_exchange (box_short _ _ _) (box_short _ _ _) _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

end Votes.Caps
#print axioms Votes.Caps.ways_le
#print axioms Votes.Caps.ways_perm

