import VoteTableRun

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

omit [Nontrivial A] in
theorem rest_card (hne : a ≠ b) : (rest b a).card = Fintype.card A - 2 := by
  rw [rest,card_erase_of_mem (mem_erase.mpr ⟨hne,mem_univ a⟩),
    card_erase_of_mem (mem_univ b),card_univ]
  omega

omit [Nontrivial A] in
theorem rest_ne (hne : a ≠ b) (hm : 3 ≤ Fintype.card A) : (rest b a).Nonempty :=
  card_pos.mp (by rw [rest_card hne];omega)

omit [Nontrivial A] in
theorem units_one {j : A} (hne : a ≠ b) (hj : j ∈ rest b a) :
    units (fun _ => 1) b a j = Fintype.card A - 3 := by
  simp [units,card_erase_of_mem hj,rest_card hne,Nat.sub_sub]

def base (n : ℕ) (r : ℝ) := v n r 1 1

theorem base_gain (hn : 0 < n) (hm : 3 ≤ Fintype.card A) (hne : a ≠ b) :
    base n (Fintype.card A - 3 : ℕ) =
    size A ^ n * Force.gain (uniform A) a (fun _ : Fin n => false) b := by
  obtain ⟨j,hj⟩ := rest_ne hne hm
  have h := v_eq (w:=fun _ => 1) hne hj (fun _ _ => Or.inl rfl) rfl hn
  rw [units_one hne hj] at h
  rw [base,h,Force.gain,Force.mean,value,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have he : size A ^ n * mass (uniform A).val x = 1 := by
    simp only [mass,uniform,prod_const,card_univ,Fintype.card_fin,←mul_pow,size_u,one_pow]
  rw [show Force.keep a (fun _ => false) x = x from rfl]
  simp only [one_mul,mass,prod_const_one]
  rw [←mul_assoc]
  unfold mass at he
  rw [he,one_mul,mul_comm]

theorem base_cutoff (hn : 0 < n) (hm : 3 ≤ Fintype.card A) :
    cutoff A n * (size A * base n (Fintype.card A - 3 : ℕ)) = size A ^ n := by
  obtain ⟨a,b,hne⟩ := exists_pair_ne A
  let s := fun _ : Fin n => false
  have h := Force.flat_prize (p:=uniform A) (a:=a) (b:=b) hn (fun _ _ => rfl) rfl hne s
  have ht : Force.times s = 0 := by simp [s,Force.times]
  rw [ht,zero_mul,sub_zero,sub_zero] at h
  have ha : Force.after (uniform A) a s = unifMean (fun x : Sample A n => (peak x : ℝ)) := by
    rfl
  rw [ha] at h
  change (1-u A) * Force.gain (uniform A) a s b = u A * slope A n at h
  rw [base_gain hn hm hne,cutoff]
  change _ * (size A * (size A ^ n * Force.gain (uniform A) a s b)) = _
  rw [div_mul_eq_mul_div,div_eq_iff (slope_pos hn).ne']
  calc
    _ = size A ^ n * (size A * ((1-u A) * Force.gain (uniform A) a s b)) := by ring
    _ = _ := by rw [h,←mul_assoc (size A) (u A),size_u,one_mul]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.base_cutoff

