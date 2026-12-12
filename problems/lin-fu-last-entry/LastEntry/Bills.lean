import LastEntry.Actions

/-! Generating sums on traces. The tick coordinate is invisible only
for a leftmost unary step at or below the cut. -/

namespace LastEntry
open PoweredCatalan Op Finset

def bill (b z y : ℤ) (t : ℕ) : Trace → ℤ
  | [] => 1
  | (x,o)::v => fee b z y (decide (x ≤ t)) o * bill b z y t v

def sumEnd (f : Trace → ℤ) (a : Word) (u : Col) : ℤ :=
  ∑ w ∈ paths 1 a, f w * u (width 1 w - 1)

variable {a : Word} {M t x : ℕ} (b z y : ℤ) (u : Col)

theorem advance_step (a : Word) (x : ℕ) (f g : Trace → ℤ) (w : Op → ℤ)
    (he : ∀ o s, f ((x,o)::s) = w o * g s) :
    sumEnd f (x::a) u = sumEnd g a (advance w u) := by
  rw [sumEnd,step_sum,sumEnd]
  apply sum_congr rfl
  intro s _
  have hp := width_pos (s:=s) (.inl (by decide : 0 < 1))
  rw [advance,Nat.sub_add_cancel hp,mul_sum]
  apply sum_congr rfl
  intro o _
  rw [he,width]
  ring

theorem table_more (ha : Alphabet M (x::a)) (h : t < x) :
    table b z y u t (x::a) = table b z y (fast b z y u) t a := by
  have hh := above.cons ha h
  rw [table_above _ _ _ _ hh,List.length_cons,power_more,
      table_above _ _ _ _ (hh.sub (List.sublist_cons_self _ _))]

theorem table_bill (ha : Alphabet M a) (t : ℕ) :
    table b z y u t a = sumEnd (bill b z y t) a u := by
  induction a generalizing u with
  | nil => simp [sumEnd,paths,width,bill]; rfl
  | cons x a ih =>
    rw [advance_step u a x _ (bill b z y t) (fee b z y (decide (x ≤ t)))
      (fun _ _ => rfl)]
    by_cases h : x ≤ t
    · rw [decide_eq_true h,table_put _ _ _ _ h,ih _ ha.cons.2.2]
      exact congrArg (sumEnd _ a) (funext (advance_low b z y u)).symm
    · rw [decide_eq_false h,table_more _ _ _ _ ha (lt_of_not_ge h),ih _ ha.cons.2.2]
      exact congrArg (sumEnd _ a) (funext (advance_high b z y u)).symm

theorem table_closed (ha : Alphabet M a) (t : ℕ) :
    closedTable b z y t a = ∑ w ∈ closed a, bill b z y t w := by
  rw [closedTable,table_bill _ _ _ _ ha,sumEnd,closed,sum_filter]
  apply sum_congr rfl
  intro w _
  have hp := width_pos (s:=w) (.inl (by decide : 0 < 1))
  by_cases h : width 1 w = 1
  · simp [basis,h]
  · simp [basis,h,show 0 ≠ width 1 w - 1 by omega]

theorem bill_raises {w : Trace} (h : above x (labels w)) (t : ℕ) :
    bill b z y (max t x) w = bill b z y t w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨i,o⟩
    have hh := h i (.head _)
    have he : i ≤ max t x ↔ i ≤ t := by omega
    simp only [bill,ih (h.sub (List.sublist_cons_self _ _)),he]

theorem fee_factor (o : Op) :
    fee b z y false o = z^hit o * y^births o * b^tick o := by
  simp [fee]

theorem bill_above {w : Trace} (h : above t (labels w)) :
    bill b z y t w = z ^ hits w * y ^ adds w * b ^ ticks w := by
  induction w with
  | nil => simp [hits,adds,ticks,bill,total]
  | cons e w ih =>
    rcases e with ⟨x,o⟩
    rw [bill,decide_eq_false (not_le.mpr (h x (.head _))),fee_factor,
      ih (h.sub (List.sublist_cons_self _ _))]
    simp only [hits,adds,ticks,total,pow_add]
    ring

end LastEntry
