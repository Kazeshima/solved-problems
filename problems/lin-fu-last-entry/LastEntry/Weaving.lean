import LastEntry.Suppress

/-! Weaving two histories. Once the left history has a unit, every
unary operation of the other history loses its chance of a tick. -/

namespace LastEntry
open PoweredCatalan Op Finset
variable {M x : ℕ} {u v w : Trace} (b z y : ℤ) (t : ℕ)

theorem left_price (i d r : ℕ) (u : Trace) (low : Bool) :
    fee b z y low (join i d (r + width 1 u)) =
    fee b 1 y low (join i d r) := by
  have hp := width_pos (s:=u) (.inl (by decide : 0 < 1))
  simp [fee_join,Nat.ne_of_gt hp]

theorem right_price (i d r : ℕ) (h : Weave u v w)
    (ha : Alphabet M (x :: labels w)) :
    fee b z y (decide (x ≤ t)) (join (width 0 v+i) d r) =
    fee b z y (decide (x ≤ max t (high (labels v)))) (join i d r) := by
  by_cases hv : v = []
  · subst v; simp [width,high]
  · have hh := h.above ha hv
    have hg := mt (width_zero (s:=v)).mp hv
    have he : x ≤ max t (high (labels v)) := le_max_of_le_right hh.le
    simp [fee_join,he,hg]

theorem passed_cut (h : Weave u v w) (ha : Alphabet M (x :: labels w)) :
    bill b z y (max t (high (x :: labels v))) u =
      bill b z y (max t (high (labels v))) u := by
  rw [high,max_comm x,← max_assoc]
  exact bill_raises b z y (fun i hi => ha.cons.2.1 i (h.parts.subLeft.subset hi)) _

theorem weave_bill (h : Weave u v w) (ha : Alphabet M (labels w)) :
    bill b z y t w =
      bill b 1 y t v * bill b z y (max t (high (labels v))) u := by
  induction h with
  | nil => simp [bill]
  | first x h _ => simp [bill,h.same,high]
  | birth x h ih =>
    rw [bill,bill,labels_cons,passed_cut b z y t h ha,ih ha.cons.2.2,fee_leaf,fee_leaf,
        mul_assoc]
  | right x i d r h _ ih =>
    rw [bill,bill,right_price b z y t i d r h ha,
      ih ha.cons.2.2]
    ring
  | left x i d r h _ ih =>
    rw [bill,bill,labels_cons,passed_cut b z y t h ha,left_price,ih ha.cons.2.2,mul_assoc]

end LastEntry
