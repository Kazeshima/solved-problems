import Shared.Order

/-!
Downsets and upsets of masks have interval spectra. In particular,
starting with any mask, every smaller positive degree is realized
by moving inserted letters only to the left, and also only to the right.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

variable {i j : Nat} {P : Mask α → Prop}

theorem degree_reverse (m : Mask α) : degree m.reverse = degree m := by
  simp [degree,score]

theorem sorted_one (u v : List α) : degree (ink true u++ink false v) = 1 := by
  apply degree_unique
  refine ⟨by omega,?_,fun _ h _ => h⟩
  simpa [ins,base] using one [] v u

def RealizesBelow (m : Mask α) :=
  Neat m → ∀ i, 0 < i → i ≤ degree m → ∃ n, Below n m ∧ degree n = i

theorem step_below : ShiftClosed (@RealizesBelow α) := by
  intro l r x y h hc k hk hle
  have hs := Below.step l r x y
  by_cases h₁ : k ≤ degree (l++(true,x)::(false,y)::r)
  · obtain ⟨n,hn,he⟩ := h (hs.neat hc) k hk h₁
    exact ⟨n,hn.trans hs,he⟩
  by_cases h₂ : degree (l++(false,y)::(true,x)::r) = k
  · exact ⟨_,.refl _,h₂⟩
  have hh := adjacent_interpolate (c:=true) (l:=l) (x:=x) (y:=y) (r:=r) (hs.neat hc)
  simp only [Bool.not_true] at hh
  rcases hh with hh|⟨he,q,hq,hw⟩
  · omega
  · exact ⟨q,hq.below,by omega⟩

theorem realize_left (hc : Neat m) (hi : 0 < i) (hj : i ≤ degree m) :
    ∃ n, Below n m ∧ degree n = i := by
  refine step_below.all m ?_ hc i hi hj
  intro _ j h₁ h₂
  rw [sorted_one] at h₂
  exact ⟨_,.refl _,by rw [sorted_one]; omega⟩

theorem realize_right (hc : Neat m) (hi : 0 < i) (hj : i ≤ degree m) :
    ∃ n, Below m n ∧ degree n = i := by
  obtain ⟨n,hn,he⟩ := realize_left hc.rev hi (by simpa [degree_reverse] using hj)
  exact ⟨n.reverse,by simpa using hn.reverse,by simpa [degree_reverse]⟩

def Spectrum (P : Mask α → Prop) (u v : List α) (j : Nat) :=
  ∃ m, P m ∧ ins m = u ∧ base m = v ∧ Exact j u v (showWord m)

theorem ideal_interval (hc : Protected u v) (hp : ∀ l r, Below l r → P r → P l)
    (h : Spectrum P u v j) (hi : 0 < i) (hj : i ≤ j) :
    Spectrum P u v i := by
  obtain ⟨m,hm,rfl,rfl,he⟩ := h
  obtain ⟨n,hn,hd⟩ := realize_left hc hi (by rw [degree_unique he]; exact hj)
  have he' := degree_exact n
  have hu : ins n = ins m := hn.read true
  have hv : base n = base m := hn.read false
  rw [hu,hv,hd] at he'
  exact ⟨n,hp _ _ hn hm,hu,hv,he'⟩

theorem filter_interval (hc : Protected u v) (hp : ∀ l r, Below l r → P l → P r)
    (h : Spectrum P u v j) (hi : 0 < i) (hj : i ≤ j) :
    Spectrum P u v i := by
  obtain ⟨m,hm,rfl,rfl,he⟩ := h
  obtain ⟨n,hn,hd⟩ := realize_right hc hi (by rw [degree_unique he]; exact hj)
  have he' := degree_exact n
  have hu : ins n = ins m := (hn.read true).symm
  have hv : base n = base m := (hn.read false).symm
  rw [hu,hv,hd] at he'
  exact ⟨n,hp _ _ hn hm,hu,hv,he'⟩

end Hughes.Gap.Shared
