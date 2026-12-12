import NoGap.Upper

/-!
# Counting the available letters

The first yx forces a direction. The source of that y cannot supply
any later x, so every remaining descent uses letters in that direction.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α}

theorem Ordered.tail (h : Ordered x y (z::u)) : Ordered x y u :=
  (show Ordered x y ([z]++u) from h).cut.2

private theorem pair_sources (h : Weave u v (y::x::w)) (hu : Ordered x y u)
    (hv : Ordered x y v) (hxy : x ≠ y) :
    ∃ s t, Weave s t w ∧ Ordered x y s ∧ Ordered x y t ∧
      ((u = y::s ∧ v = x::t ∧ x ∉ s) ∨ (u = x::s ∧ v = y::t ∧ x ∉ t)) := by
  cases h with
  | @left a b _ _ h' =>
    have hh := (show Ordered x y ([y]++a) from hu).after_y hxy (by simp)
    cases h' with
    | left _ _ => exact False.elim (hh (by simp))
    | right _ h'' => exact ⟨_,_,h'',hu.tail,hv.tail,Or.inl ⟨rfl,rfl,hh⟩⟩
  | @right a b _ _ h' =>
    have hh := (show Ordered x y ([y]++b) from hv).after_y hxy (by simp)
    cases h' with
    | left _ h'' => exact ⟨_,_,h'',hu.tail,hv.tail,Or.inr ⟨rfl,rfl,hh⟩⟩
    | right _ _ => exact False.elim (hh (by simp))

variable [DecidableEq α]

theorem Weave.capacity (h : Weave u v w) (hu : Ordered x y u)
    (hv : Ordered x y v) (hxy : x ≠ y) :
    (drops x y w ≤ u.count y ∧ drops x y w ≤ v.count x) ∨
    (drops x y w ≤ u.count x ∧ drops x y w ≤ v.count y) := by
  generalize he : drops x y w = n
  induction n generalizing u v w with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b,ha,_,hb⟩ := first_drop (show 0 < drops x y w by omega)
    simp only [drops,hxy,false_and,if_false,Nat.add_zero] at hb
    obtain ⟨p,q,l,r,rfl,rfl,_,hr⟩ := h.split (a:=a) (b:=y::x::b) (by simp [ha])
    obtain ⟨s,t,hw,hs,ht,hh⟩ := pair_sources hr hu.cut.2 hv.cut.2 hxy
    have hc := ih hw hs ht (by omega)
    rcases hh with ⟨rfl,rfl,hx⟩|⟨rfl,rfl,hx⟩
    · have := List.count_eq_zero.mpr hx
      left
      simp only [List.count_append,List.count_cons_self]
      omega
    · have := List.count_eq_zero.mpr hx
      right
      simp only [List.count_append,List.count_cons_self]
      omega

theorem source_bound {p q c d n : Nat} (hxy : x ≠ y)
    (h : Exact n (run x p++run y q) (run x c++run y d) w) :
    n ≤ max (min q c) (min p d) + 1 := by
  have hu : Ordered x y (run x p++run y q) := ⟨p,q,rfl⟩
  have hv : Ordered x y (run x c++run y d) := ⟨c,d,rfl⟩
  have hw := Weave.from_insert h.2.1
  have ha := hw.capacity hu hv hxy
  have hb := h.2.2 _ (Nat.succ_pos _) (hw.upper (hw.binary hu.binary hv.binary))
  simp [run,List.count_replicate,hxy,Ne.symm hxy] at ha
  omega

end Hughes.Gap
