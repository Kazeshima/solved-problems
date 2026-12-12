import LastEntry.LastDigit

/-! Require that every tick occur on a label at most m. In chronological
order the first n-m steps of a closed history must then be quiet. -/

namespace LastEntry
open PoweredCatalan Finset

def tally (b z y : ℤ) (m : ℕ) (s : Trace) : ℤ :=
  if lastTick s ≤ m then z ^ hits s * y ^ adds s * b ^ ticks s else 0

def evalTrace (b z y : ℤ) (u : Col) (m : ℕ) (a : Word) : ℤ :=
  power (quiet z y) (highN m a) (power (fast b z y) (lowN m a) u) 0

variable (b z y : ℤ) (m : ℕ) {a : Word} {M x : ℕ} (u : Col)

theorem tally_step (x : ℕ) (o : Op) (s : Trace) :
    tally b z y m ((x,o)::s) =
      (if x ≤ m then fee b z y false o else mute b z y o) * tally b z y m s := by
  simp only [tally,mute,lastTick,fee_factor,hits,adds,ticks,total,pow_add]
  by_cases hs : lastTick s ≤ m <;> by_cases hx : x ≤ m <;> by_cases ht : tick o = 0 <;>
    simp only [hs,hx,ht,max_le_iff,true_and,false_and,ite_true,ite_false,if_pos,if_neg,
      not_true_eq_false,not_false_eq_true,mul_zero,zero_mul] <;> ring

theorem tally_trace (ha : Alphabet M a) :
    evalTrace b z y u m a = sumEnd (tally b z y m) a u := by
  induction a generalizing u with
  | nil => simp [sumEnd,paths,width,tally,lastTick,hits,adds,ticks,total]; rfl
  | cons x a ih =>
    rw [advance_step u a x _ (tally b z y m)
      (fun o => if x ≤ m then fee b z y false o else mute b z y o) (tally_step b z y m x)]
    by_cases hx : x ≤ m
    · simp only [if_pos hx]
      rw [funext (advance_high b z y u),← ih _ ha.cons.2.2,evalTrace,evalTrace,
        (low_cons hx a).1,(low_cons hx a).2,power_more]
    · have h := above.cons ha (lt_of_not_ge hx)
      have hh := h.sub (List.sublist_cons_self x a)
      simp only [if_neg hx]
      rw [funext (advance_mute b z y u),← ih _ ha.cons.2.2,evalTrace,evalTrace,
        (no_low h).1,(no_low h).2,(no_low hh).1,(no_low hh).2,List.length_cons,
        power_zero,power_zero,power_more]

theorem tally_closed (ha : Alphabet M a) :
    evalTrace b z y (basis 0) m a = ∑ w ∈ closed a, tally b z y m w := by
  rw [tally_trace _ _ _ _ _ ha,sumEnd,closed,sum_filter]
  apply sum_congr rfl
  intro w _
  have hp := width_pos (s:=w) (.inl (by decide : 0 < 1))
  by_cases h : width 1 w = 1
  · simp [basis,h]
  · simp [basis,h,show 0 ≠ width 1 w - 1 by omega]

end LastEntry
