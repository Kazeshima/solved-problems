import NoGap.Cost

/-!
# Adjacent exchanges generate the shuffle masks

Start with the inserted word followed by the base. Adjacent moves
of a base letter to the left suffice to reach every mask.
-/

namespace Hughes.Gap
variable {α : Type}

def ShiftClosed (P : Mask α → Prop) : Prop :=
  ∀ (l r : Mask α) (x y : α),
    P (l++(true,x)::(false,y)::r) → P (l++(false,y)::(true,x)::r)

variable {P : Mask α → Prop}

private theorem cross (hp : ShiftClosed P) (l r : Mask α) (y : α) (u : List α)
    (h : P (l++(ink true u++(false,y)::r))) :
    P (l++(false,y)::(ink true u++r)) := by
  induction u generalizing l with
  | nil => exact h
  | cons x u ih =>
    apply hp l (ink true u++r) x y
    simpa using ih (l++[(true,x)]) (by simpa using h)

theorem ShiftClosed.induction (hp : ShiftClosed P) (m l : Mask α)
    (h : P (l++(ink true (ins m)++ink false (base m)))) : P (l++m) := by
  induction m generalizing l with
  | nil => exact h
  | cons a m ih =>
    obtain ⟨b,x⟩ := a
    cases b
    · have hh := cross hp l (ink false (base m)) x (ins m) h
      simpa using ih (l++[(false,x)]) (by simpa using hh)
    · simpa using ih (l++[(true,x)]) (by simpa [ins,base] using h)

theorem ShiftClosed.all (hp : ShiftClosed P) (m : Mask α)
    (h : P (ink true (ins m)++ink false (base m))) : P m :=
  hp.induction m [] h

end Hughes.Gap
