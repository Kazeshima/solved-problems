import Marker.BaseMask

/-!
# An untouched first gap contributes a start

The extra start at the first non-x letter survives in every mask
whose marker lies beyond that letter.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {l u a b s t : List α}
  {p q d e g i j : Nat} {m : Mask α}

namespace FreeFirst

theorem stretch (h : FreeFirst x a s p d) (i j : Nat) :
    FreeFirst x (a++run x i) (s++run x (i+j)) (p+j) d := by
  obtain ⟨c,z,l,r,hz,rfl,rfl,he⟩ := h
  exact ⟨c,z,l++run x i,r++run x (i+j),hz,by simp,by simp,he.stretch i j⟩

theorem extra_last (h : FreeFirst x a s p d) : FreeFirst x a (s++[x]) (p+1) d := by
  simpa using h.stretch 0 1

theorem cost (h : FreeFirst x (ins m) (showWord m) p d)
    (hv : base m = run x p) : d+1 ≤ starts false m := by
  have hh := h.lower (m:=m) (n:=[]) (t:=0) (by simp) rfl
    (fun z hz => run_mem (hv ▸ hz)) (Or.inl rfl)
  simpa using hh

variable [DecidableEq α]

theorem inherited (h : FreeFirst x a s p d) (h' : Expansion x l u q e)
    (hb : a++b = l++t) {r v : List α} (ho : s++r = u++v)
    (hle : other x s ≤ other x u) : FreeFirst x l u q e := by
  obtain ⟨c,z,k,w,hz,rfl,rfl,hh⟩ := h
  cases h' with
  | last => simp [other,hz] at hle
  | gap i j y hy he =>
    simp only [List.append_assoc,List.cons_append] at hb ho
    obtain ⟨rfl,rfl,_⟩ := run_compare hz hy hb
    obtain ⟨hi,_,_⟩ := run_compare hz hz ho
    have hj : j=0 := by omega
    subst j
    simp [occupied]
    exact ⟨c,z,_,_,hz,rfl,rfl,he⟩

end FreeFirst

structure FreeSide (x z : α) (a s : List α) (p d g : Nat) : Prop where
  side : Side x z a s p d g
  first : FreeFirst x a s p d

variable [DecidableEq α]

theorem free_side (hz : z ≠ x) (h : d < other x a) :
    ∃ s, FreeSide x z a s d d 0 := by
  obtain ⟨s,hs⟩ := free_first x a (Nat.le_refl d) h
  exact ⟨s,⟨hs.expansion,hs.expansion.close rfl hz⟩,hs⟩

theorem free_active (hz : z ≠ x) (h : d < other x a) (hp : d < p) :
    ∃ s, FreeSide x z a s p d 1 := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨s,hs⟩ := free_first x a (by omega : d ≤ p) h
    exact ⟨s++[x],⟨hs.extra_last.expansion,by simpa using hs.expansion.grow hz⟩,hs.extra_last⟩

end Hughes.Gap
