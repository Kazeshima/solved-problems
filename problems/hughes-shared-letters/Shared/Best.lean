import Shared.Economy
import Shared.Cover

/-!
Optimality at arbitrary boundary tags. In a nonoptimal mask
we can always find an improving interval beginning at a switch.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def Optimal (a b : Bool) (m : Mask α) :=
  ∀ n, Same m n → walk a m b ≤ walk a n b

abbrev Best (m : Mask α) := Optimal false false m

theorem Optimal.rev (h : Optimal a b m) : Optimal b a m.reverse := by
  intro n hn
  have hh := h n.reverse (by simpa using hn.reverse)
  simpa using hh

theorem Optimal.localize (h : Optimal a b (l++m++r)) :
    Optimal (tl a l) (hd r b) m := by
  intro n hn
  have hk := h _ (same_app (same_app (same_refl l) hn) (same_refl r))
  rw [walk_mid, walk_mid] at hk
  omega

theorem Optimal.post (h : Optimal a b (l++r)) : Optimal (tl a l) b r := by
  intro n hn
  have hk := h _ (same_app (same_refl l) hn)
  rw [walk_app,walk_app] at hk
  omega

theorem Optimal.noAct (h : Optimal a b m) (k : Act m n)
    (hl : hd m a ≠ a) (hr : tl b m ≠ b) : False :=
  Nat.not_le.mpr ((k.saving _ _).mpr ⟨hl,hr⟩) (h n k.same)

theorem Optimal.noSave (h : Optimal a b m) (k : Saving a b m) : False := by
  obtain ⟨n,hs,hw⟩ := k.improve
  exact Nat.not_le.mpr hw (h n hs)

theorem saving_of_nonoptimal (h : ¬ Optimal a b m) (hc : Neat m) :
    Saving a b m := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro n hs
  rcases covers hs hc with hk|hk
  · obtain ⟨p,hp,c⟩ := hk a b
    exact Nat.le_trans (Nat.le_of_not_gt fun e => hn (hp.saving e)) c
  · obtain ⟨p,hp,c⟩ := hk a b
    exact False.elim (hn (hp.saving c))

def FrontSave (a b : Bool) (m : Mask α) :=
  ∃ p r q, m = p++r ∧ Headed p q ∧ hd p a ≠ a ∧ tl (hd r b) p ≠ hd r b

theorem Saving.cons (h : Saving a b ((c,x)::m)) :
    FrontSave a b ((c,x)::m) ∨ Saving c b m := by
  obtain ⟨l,p,r,q,he,hp,hl,hr⟩ := h
  cases l with
  | nil => exact Or.inl ⟨p,r,q,he,hp,hl,hr⟩
  | cons z l =>
    obtain ⟨rfl,he'⟩ := List.cons.inj he
    exact Or.inr ⟨l,p,r,q,he',hp,by simpa using hl,hr⟩

theorem Saving.skip (h : Saving a b (ink a u++m)) : Saving a b m := by
  induction u with
  | nil => exact h
  | cons x u ih =>
    rcases (show Saving a b ((a,x)::(ink a u++m)) from h).cons with
      ⟨p,r,q,he,hp,hl,hr⟩|hs
    · have h' := congrArg (fun t => hd t a) he
      simp only [hd_cons,hd_append] at h'
      exact (hl ((hd_def hp.ne a _).trans h'.symm)).elim
    · exact ih hs

theorem Saving.first (h : Saving false b (ink false v++(ink true u++r)))
    (hu : u ≠ []) (hr : Optimal true b r) : FrontSave false b (ink true u++r) := by
  cases u with
  | nil => contradiction
  | cons x u =>
    rcases (show Saving false b ((true,x)::(ink true u++r)) from h.skip).cons with k|k
    · exact k
    · exact (hr.noSave k.skip).elim

end Hughes.Gap.Shared
