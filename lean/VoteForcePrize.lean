import VoteForceWin

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def prize (p : Dist A) (a : A) (s : Fin n → Bool) (j : A) :=
  mean p fun x => ((peak (keep a s x):ℝ) - residual a s x) * (plurality (keep a s x)).val j

theorem prize_same {j : A} (h : p.val j = p.val b) (ha : a ≠ b) (hj : a ≠ j) (s : Fin n → Bool) :
    prize p a s j = prize p a s b := by
  refine Fintype.sum_equiv (label (Equiv.swap j b)) _ _ fun x => ?_
  have hh := keep_label s x a (Equiv.swap j b)
  rw [Equiv.swap_apply_of_ne_of_ne hj ha] at hh
  have hw := plurality_label (Equiv.swap j b) (keep a s x) j
  rw [Equiv.swap_apply_left] at hw
  have hr : residual a s (label (Equiv.swap j b) x) = residual a s x := by
    have hx (y : Sample A n) : (count (keep a s y) a:ℝ) = residual a s y + times s := by
      simp [count_keep,residual,pure]
    have hq := count_label (Equiv.swap j b) (keep a s x) a
    rw [Equiv.swap_apply_of_ne_of_ne hj ha,←hh] at hq
    exact add_right_cancel ((hx _).symm.trans ((congrArg Nat.cast hq).trans (hx _)))
  simp only [eq_pull h,hh,peak_label,hr,hw]

theorem prize_zero (hn : 0 < n) {j : A} (hj : p.val j = 0) (hne : a ≠ j)
    (s : Fin n → Bool) : prize p a s j = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun x : Sample A n =>
    mass p.val x * (plurality (keep a s x)).val j)
    (fun x _ => mul_nonneg (mass_nn _ _) (Dist.nn _ _))).mp (win_zero hn hj hne s)
  refine sum_eq_zero fun x hx => ?_
  simp only [mul_left_comm (mass p.val x),hz x hx,mul_zero]

theorem prize_self (p : Dist A) (a : A) (s : Fin n → Bool) :
    prize p a s a = times s * win p a s a := by
  unfold prize mean win
  rw [mean,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (plurality (keep a s x)).val a = 0
  · simp [h]
  simp only [←plurality_top _ _ h,count_keep,residual,pure,if_true,mul_one]
  ring

theorem prize_sum (p : Dist A) (a : A) (s : Fin n → Bool) :
    ∑ j, prize p a s j = after p a s - (n-times s) * p.val a := by
  rw [←mean_residual]
  unfold prize after mean
  rw [sum_comm]
  simp_rw [←mul_sum,Dist.total,mul_one,mul_sub,sum_sub_distrib]

omit [Nontrivial A] in
theorem flat_sum {f : A → ℝ} (h : Flat p a)
    (hz : ∀ j, p.val j = 0 → a ≠ j → f j = 0)
    (he : ∀ j, p.val j = p.val a → a ≠ j → f j = f b) :
    (1-p.val a) * f b = p.val a * ((∑ j, f j) - f a) := by
  have hx : ∑ j ∈ univ.erase a, p.val j = 1 - p.val a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),p.total]
  rw [←hx,←sum_erase_add univ f (mem_univ a),add_sub_cancel_right,sum_mul,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hne := (mem_erase.mp hj).1.symm
  rcases (p.nn j).eq_or_lt with h₀|hp
  · rw [hz j h₀.symm hne,←h₀,zero_mul,mul_zero]
  rw [he j (h j hp) hne,h j hp]

theorem flat_win (hn : 0 < n) (h : Flat p a) (he : p.val a = p.val b) (ha : a ≠ b)
    (s : Fin n → Bool) : p.val b * (1 - win p a s a + win p a s b) = win p a s b := by
  have hx := flat_sum (f:=win p a s) h (fun _ hj hne => win_zero hn hj hne s)
    (fun _ hj hne => win_same (hj.trans he) ha hne s)
  rw [win_sum,he] at hx
  linarith only [hx]

theorem flat_prize (hn : 0 < n) (h : Flat p a) (he : p.val a = p.val b) (ha : a ≠ b)
    (s : Fin n → Bool) :
    (1-p.val a) * gain p a s b =
    p.val a * (after p a s - (n-times s) * p.val a - times s * win p a s a) := by
  have hx := flat_sum (f:=prize p a s) h (fun _ hj hne => prize_zero hn hj hne s)
    (fun _ hj hne => prize_same (hj.trans he) ha hne s)
  rw [prize_sum,prize_self] at hx
  rw [gain_eq he ha]
  exact hx

end Votes.Phase.Force
#print axioms Votes.Phase.Force.flat_prize

