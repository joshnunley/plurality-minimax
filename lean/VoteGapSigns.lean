import VoteOrdinary

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {k l g w : ℕ}

theorem hit_same (h : l < k) (hgw : w < g) :
    0 ≤ diff q.hit q.hit k l g w := by
  apply diff_nn h.le hgw.le (mul_nonneg (q.hit_nn _ _) (q.hit_nn _ _))
  rw [q.hit_eq _ (by omega : 0 < g),q.hit_eq _ (by omega : 0 < g)]
  rcases Nat.eq_zero_or_pos w with rfl|hw
  · change TT _ * T _ ≤ T _ * TT _
    have he := q.same_zero h g 0 (z:=fun t => t) continuous_id (fun _ ht => ht.1)
    simpa only [TT,T,sq,mul_assoc,Nat.add_zero] using he
  rw [q.hit_eq _ hw,q.hit_eq _ hw]
  exact q.shift_compare h hgw (show 0 ≤ 1 by omega)
    (z:=fun t => t) (u:=fun t => t) continuous_id continuous_id
    (fun _ ht => ht.1) (fun _ ht => ht.1) 0

theorem join_same (h : l < k) (hgw : w < g) :
    0 ≤ diff q.join q.join k l g w := by
  apply diff_nn h.le hgw.le (mul_nonneg (q.join_nn _ _) (q.join_nn _ _))
  rw [q.join_eq _ (by omega : 0 < g),q.join_eq _ (by omega : 0 < g)]
  rcases Nat.eq_zero_or_pos w with rfl|hw
  · change TB _ * B _ ≤ B _ * TB _
    have he := q.same_zero h g 1 (z:=fun t => 1-t) (continuous_const.sub continuous_id)
      (fun _ ht => sub_nonneg.mpr ht.2)
    simpa only [TB,B,mul_assoc] using he
  rw [q.join_eq _ hw,q.join_eq _ hw]
  exact q.shift_compare h hgw le_rfl
    (z:=fun t => 1-t) (u:=fun t => 1-t)
    (continuous_const.sub continuous_id) (continuous_const.sub continuous_id)
    (fun _ ht => sub_nonneg.mpr ht.2) (fun _ ht => sub_nonneg.mpr ht.2) 1

theorem hit_join (hl : 1 ≤ l) (h : l ≤ k) (hw : 0 < w) (hgw : w < g) :
    0 ≤ diff q.hit q.join k l g w := by
  apply diff_nn h hgw.le (mul_nonneg (q.hit_nn _ _) (q.join_nn _ _))
  rw [q.hit_eq _ hw,q.hit_eq _ (hw.trans hgw),q.join_eq _ hw,q.join_eq _ (hw.trans hgw)]
  rcases h.eq_or_lt with rfl|hh
  · exact q.equal hl hgw.le
  exact q.shift_compare hh hgw (show 0 ≤ 1 by omega)
    (z:=fun t => t) (u:=fun t => 1-t) continuous_id (continuous_const.sub continuous_id)
    (fun _ ht => ht.1) (fun _ ht => sub_nonneg.mpr ht.2) 1

theorem join_hit (h : l < k) (hw : 0 < w) (hgw : w < g) :
    0 ≤ diff q.join q.hit k l g w := by
  apply diff_nn h.le hgw.le (mul_nonneg (q.join_nn _ _) (q.hit_nn _ _))
  rw [q.hit_eq _ hw,q.hit_eq _ (hw.trans hgw),q.join_eq _ hw,q.join_eq _ (hw.trans hgw)]
  exact q.shift_compare h hgw le_rfl
    (z:=fun t => 1-t) (u:=fun t => t) (continuous_const.sub continuous_id) continuous_id
    (fun _ ht => sub_nonneg.mpr ht.2) (fun _ ht => ht.1) 0

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.hit_join
#print axioms Votes.Caps.Boxes.join_same

