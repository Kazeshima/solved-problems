import Cycle.Trail

/-!
# Recovering every competing mask

With a fixed label sequence and the two projections there is at most one
labelled word. This identifies path minimality with actual mask minimality.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

def label (m : Mask α) := m.map Prod.fst

theorem label_len (he : label m = label s) (b : Bool) :
    (readSide b m).length = (readSide b s).length := by
  induction m generalizing s with
  | nil => cases s <;> simp_all [label]
  | cons a m ih =>
    obtain ⟨c,x⟩ := a
    cases s with
    | nil => simp [label] at he
    | cons a s =>
      obtain ⟨d,y⟩ := a
      simp only [label,List.map_cons,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      have hh := ih he
      by_cases hg : c = b <;> simp [hg,hh]

theorem label_unique (he : label m = label s) (hs : ∀ b, readSide b m = readSide b s) :
    m = s := by
  induction m generalizing s with
  | nil => cases s <;> simp_all [label]
  | cons a m ih =>
    obtain ⟨c,x⟩ := a
    cases s with
    | nil => simp [label] at he
    | cons a s =>
      obtain ⟨d,y⟩ := a
      simp only [label,List.map_cons,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      have hh := hs c
      simp at hh
      obtain ⟨rfl,hh⟩ := hh
      apply congrArg (List.cons (c,x))
      apply ih he
      intro b
      by_cases hb : c = b
      · subst b; exact hh
      simpa [hb] using hs b

def encode (l r : Bool) (m : Mask α) : Path
  | 0 => l
  | i+1 => (label m)[i]?.getD r

theorem encode_left (l r : Bool) (m : Mask α) : encode l r m 0 = l := rfl
theorem encode_right (l r : Bool) (m : Mask α) (he : m.length = n) :
    encode l r m (n+1) = r := by
  rw [encode,List.getElem?_eq_none (by simp [label,he])]
  rfl

theorem trail_encode (hm : Reads g m) (l r : Bool) (hl : m.length = n) :
    trail g (encode l r m) n = m := by
  have he : label (trail g (encode l r m) n) = label m := by
    refine List.ext_getElem (by simp [label,hl]) ?_
    intro i hi hj
    conv => lhs; unfold label; rw [List.getElem_map,trail_get]
    change encode l r m (i+1) = (label m)[i]
    rw [encode,List.getElem?_eq_getElem hj]
    rfl
  apply label_unique he
  intro b
  rw [trail_reads g _ n b,label_len he b]
  exact (hm b).symm

theorem Reads.best_iff (hs : Reads g m) (hl : m.length = n) :
    Best l r m ↔ Minimal n g (encode l r m) := by
  let h := encode l r m
  have hw : trail g h n = m := trail_encode hs _ _ hl
  have h0 : h 0 = l := rfl
  have h1 : h (n+1) = r := encode_right _ _ _ hl
  constructor
  · intro hm p he hb ho
    change Ends n h p at he
    have hh : Same m (trail g p n) := by rw [← hw]; exact trail_same hb ho
    have hc := hm _ hh
    change turns n h ≤ turns n p
    have hj := trail_turns g h n
    have hp := trail_turns g p n
    rw [hw,h0,h1] at hj
    rw [←he.1,←he.2,h0,h1] at hp
    omega
  intro hm s he
  have hse : Reads g s := by
    intro b
    rw [←flip_side he b]
    exact hs b
  have ls := (same_size he).symm.trans hl
  let p := encode l r s
  have hq : trail g p n = s := trail_encode hse _ _ ls
  have hp0 : p 0 = l := rfl
  have hp1 : p (n+1) = r := encode_right _ _ _ ls
  have hh : Same (trail g h n) (trail g p n) := by rw [hw,hq]; exact he
  obtain ⟨hb,ho⟩ := trail_equal hh
  have hc : turns n h ≤ turns n p := hm _ ⟨rfl,h1.trans hp1.symm⟩ hb ho
  have hj := trail_turns g h n
  have hp := trail_turns g p n
  rw [hw,h0,h1] at hj
  rw [hq,hp0,hp1] at hp
  omega

theorem Minimal.best (hm : Minimal n g h) (hl : h 0 = l) (hr : h (n+1) = r) :
    Best l r (trail g h n) := by
  intro s he
  have hs : Reads g s := by
    intro b
    rw [←flip_side he b]
    exact trail_reads g h n b
  have ls := (same_size he).symm.trans (trail_length _ _ _)
  let p := encode l r s
  have hw : trail g p n = s := trail_encode hs _ _ ls
  have h₀ : p 0 = l := rfl
  have h₁ : p (n+1) = r := encode_right _ _ _ ls
  have hh : Same (trail g h n) (trail g p n) := by rw [hw]; exact he
  obtain ⟨hb,ho⟩ := trail_equal hh
  have hc := hm p ⟨hl.trans h₀.symm,hr.trans h₁.symm⟩ hb ho
  have hj := trail_turns g h n
  have hp := trail_turns g p n
  rw [hl,hr] at hj
  rw [hw,h₀,h₁] at hp
  omega

end Hughes.Cycle
