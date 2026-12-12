import Cycle.Choice

/-!
# Descent for paths with a prescribed free set

The hypothesis is a spacing law at the count discrepancy of every cheaper
compatible path. It suffices to pick a single nearest path.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

structure Witness (n : Nat) (E : Nat → Prop) (h w : Path) (x y z : Nat) : Prop where
  fits : Fits n E h w
  same : Balanced n h w
  count : turns n w = turns n h
  good : Good n E w x y z

theorem descent (hl : Least n E h) (hr : 3 ≤ turns n h)
    (hs : ∀ p : Path, Fits n E h p → ∀ e, Spaced n E h (diff n h p e)) :
    ∃ w x y z, Witness n E h w x y z := by
  by_cases hex : ∃ p, Short n E h p
  · obtain ⟨p,e,d,hn⟩ := hl.nearest hex
    have hg : Spaced n E h d := by rw [← hn.value]; exact hs p hn.fits e
    obtain ⟨x,z,ht⟩ := hn.tight hg
    obtain ⟨hw,hx,hz⟩ := ht.ready hn hl hg
    suffices ∃ i j k, Good n E (flip p x z) i j k by
      obtain ⟨i,j,k,hg'⟩ := this
      exact ⟨_,i,j,k,hw.matchW,hw.same,hw.count,hg'⟩
    by_cases hi : ∃ t, x < t ∧ t < z ∧ step (flip p x z) t = true
    · obtain ⟨a,b,ha,hA,hB⟩ := ht.inner hn hx hz hi
      exact ⟨x,a,b,hw.short ha ht.left hA hB⟩
    have hp : Span (flip p x z) x z := by
      refine ⟨ht.lt,hx,hz,?_⟩
      intro i xi iz
      cases hb : step (flip p x z) i
      · rfl
      exact False.elim (hi ⟨i,xi,iz,hb⟩)
    rcases hp.extend ht.le (by rw [hw.count]; exact hr) with ⟨k,hk⟩ | ⟨i,hi'⟩
    · exact ⟨x,z,k,hw.left_pair hk ht.left ht.right⟩
    · exact ⟨i,x,z,hw.right_pair hi' ht.left ht.right⟩
  obtain ⟨x,y,z,ht⟩ := sparse_triple (E:=E) hr (by
    rintro ⟨p,hp,hc⟩
    exact hex ⟨p,hp,hc⟩)
  exact ⟨h,x,y,z,Fits.refl _,rfl,rfl,ht⟩

end Hughes.Cycle
