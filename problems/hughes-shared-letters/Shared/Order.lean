import Shared.Adjacent
import Shared.Spectrum

/-!
The shuffle order moves one inserted letter to the left at a
time. We compare globally minimal degrees of the resulting words,
without restricting the masks used to compute those minima.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

variable {p q : Mask α} {c : Bool}

theorem positive_score (hu : ins m ≠ []) : 0 < score m := by
  obtain ⟨p,hp,k,_⟩ := realizes false false m
  have hh : readSide (!false) p ≠ [] := by rw [hp.left] at hu; exact hu
  have h := walk_return (b:=false) hh
  rw [walk_cost,ch_rfl] at h
  rw [score_eq hp k]
  omega

theorem degree_score (hu : ins m ≠ []) : degree m = score m :=
  Nat.max_eq_right (positive_score hu)

theorem adjacent_interpolate (hc : Neat (l++(c,x)::(!c,y)::r)) :
    degree (l++(!c,y)::(c,x)::r) ≤ degree (l++(c,x)::(!c,y)::r) + 1 ∨
    (degree (l++(!c,y)::(c,x)::r) = degree (l++(c,x)::(!c,y)::r) + 2 ∧
      ∃ q, Block c (l++(!c,y)::(c,x)::r) q ∧
        degree q = degree (l++(c,x)::(!c,y)::r) + 1) := by
  have hl : ins (l++(c,x)::(!c,y)::r) ≠ [] := by cases c <;> simp [ins]
  have hr : ins (l++(!c,y)::(c,x)::r) ≠ [] := by cases c <;> simp [ins]
  rw [degree_score hl, degree_score hr]
  rcases adjacent_bridge false false hc with he|⟨he,q,hq,hw⟩
  · rw [score_doubled,score_doubled] at he
    left; omega
  · rw [score_doubled,score_doubled] at he hw
    exact Or.inr ⟨by omega,q,hq,by unfold degree; omega⟩

inductive Below : Mask α → Mask α → Prop
  | refl (m : Mask α) : Below m m
  | step (l r : Mask α) (x y : α) : Below (l++(true,x)::(false,y)::r)
      (l++(false,y)::(true,x)::r)
  | trans {l m n} (h : Below l m) (k : Below m n) : Below l n

theorem Below.read (h : Below m n) (c : Bool) : readSide c m = readSide c n := by
  induction h with
  | refl => rfl
  | step => cases c <;> simp
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem Below.reverse (h : Below m n) : Below n.reverse m.reverse := by
  induction h with
  | refl => exact .refl _
  | step l r x y => simpa using Below.step r.reverse l.reverse x y
  | trans _ _ h₁ h₂ => exact h₂.trans h₁

theorem Below.neat (h : Below m n) (hc : Neat n) : Neat m := by
  unfold Neat ins base
  rw [h.read,h.read]
  exact hc

theorem Below.stretch (h : Below m n) (l r : Mask α) :
    Below (l++m++r) (l++n++r) := by
  induction h with
  | refl => exact .refl _
  | step s t x y => simpa using Below.step (l++s) (t++r) x y
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sorted_below (m : Mask α) : Below (ink true (ins m)++ink false (base m)) m := by
  let z := ink true (ins m)++ink false (base m)
  have hc : ShiftClosed (Below z) := fun l r x y h => h.trans (.step l r x y)
  exact hc.all m (.refl _)

theorem Block.below (h : Block true m n) : Below n m := by
  obtain ⟨l,r,u,v,rfl,rfl,_⟩ := h
  have hh : Below (ink true u++ink false v) (ink false v++ink true u) := by
    simpa [ins,base] using sorted_below (ink false v++ink true u)
  exact hh.stretch _ _

end Hughes.Gap.Shared
