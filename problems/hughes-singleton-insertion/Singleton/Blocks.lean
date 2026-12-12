import Std

/-!
# Bounded insertion for arbitrary words

An insertion with k slots may have empty pieces. Its minimum degree is
positive, as in Hughes, Section 2. A two-slot split may run across either
outer context. We record exactly the surviving positional constraints.
-/

namespace Hughes
variable {α : Type}

inductive Insert : Nat → List α → List α → List α → Prop
  | zero (v : List α) : Insert 0 [] v v
  | step {k u v w} (x y : List α) (rest : Insert k u v w) :
      Insert (k+1) (y ++ u) (x ++ v) (x ++ (y ++ w))

def Exact (k : Nat) (u v w : List α) : Prop :=
  0 < k ∧ Insert k u v w ∧ ∀ j, 0 < j → Insert j u v w → k ≤ j

theorem one (x y u : List α) : Insert 1 u (x++y) (x++u++y) := by
  simpa only [List.append_nil,List.append_assoc] using Insert.step x u (Insert.zero y)

theorem two (x y z a b : List α) :
    Insert 2 (a++b) (x++y++z) (x++a++y++b++z) := by
  simpa only [List.append_assoc] using Insert.step x a (one y z b)

theorem three (x y z r a b c : List α) :
    Insert 3 (a++b++c) (x++y++z++r) (x++a++y++b++z++c++r) := by
  simpa only [List.append_assoc] using Insert.step x a (two y z r b c)

theorem as_one {u v w : List α} (h : Insert 1 u v w) :
    ∃ x y, v = x++y ∧ w = x++u++y := by
  cases h with
  | step x a rest =>
    cases rest with
    | zero => exact ⟨x,_,rfl,by simp⟩

theorem as_two {u v w : List α} (h : Insert 2 u v w) :
    ∃ x y z a b, u = a++b ∧ v = x++y++z ∧ w = x++a++y++b++z := by
  cases h with
  | step x a rest =>
    obtain ⟨y,z,rfl,rfl⟩ := as_one rest
    exact ⟨x,y,z,a,_,rfl,by simp,by simp⟩

theorem exact_three {u v w : List α} (h : Insert 3 u v w) :
    Exact 3 u v w ↔ ¬ Insert 2 u v w := by
  refine ⟨fun h₃ h₂ => by have := h₃.2.2 2 (by decide) h₂; omega, ?_⟩
  intro hn
  refine ⟨by decide,h,?_⟩
  intro j hj hw
  apply Classical.byContradiction
  intro hlo
  apply hn
  obtain rfl|rfl : j = 1 ∨ j = 2 := by omega
  · obtain ⟨x,y,rfl,rfl⟩ := as_one hw
    simpa using two x [] y u []
  · exact hw

theorem exact_two {u v w : List α} (h : Insert 2 u v w) (h₁ : ¬Insert 1 u v w) :
    Exact 2 u v w := by
  refine ⟨by decide,h,?_⟩
  intro j hj h'
  apply Classical.byContradiction
  intro hlo
  have : j = 1 := by omega
  subst j
  exact h₁ h'

/-- The subword x is based at position l.length. -/
theorem local_get (l x r : List α) {t : Nat} (h : t < x.length) :
    (l++x++r)[l.length+t]? = x[t]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left h]

/-- At each base position t, the offset is 0, r, or the whole inserted length.
The inserted letters themselves are literal only at interior cuts. -/
structure Split (u v w : List α) (i y r : Nat) : Prop where
  cuts : i ≤ y
  stop : y ≤ v.length
  size : r ≤ u.length
  front : ∀ t, t < i → w[t]? = v[t]?
  middle : ∀ t, i ≤ t → t < y → w[r+t]? = v[t]?
  back : ∀ t, y ≤ t → t < v.length → w[u.length+t]? = v[t]?
  first : 0 < i → i < v.length → ∀ t, t < r → w[i+t]? = u[t]?
  second : 0 < y → y < v.length → ∀ t, r ≤ t → t < u.length → w[y+t]? = u[t]?

theorem clip {L R u v w x y z a b : List α}
    (hu : u = a++b) (hv : L++v++R = x++y++z)
    (hw : L++w++R = x++a++y++b++z) :
    Split u v w (min v.length (x.length-L.length))
      (min v.length (x.length+y.length-L.length)) a.length := by
  have hlen : w.length = u.length + v.length := by
    have h₁ := congrArg List.length hw
    have h₂ := congrArg List.length hv
    have h₃ := congrArg List.length hu
    simp only [List.length_append] at h₁ h₂ h₃
    omega
  subst u
  simp only [List.length_append] at hlen
  refine ⟨by omega,by omega,by simp,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [← local_get L w R (by omega : t < w.length),
        ← local_get L v R (by omega : t < v.length),hv,hw]
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  · intro t ht h'
    rw [← local_get L w R (by omega : a.length+t < w.length),
        ← local_get L v R (by omega : t < v.length),hv,hw]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)]
    congr 1
    omega
  · intro t ht h'
    rw [List.length_append,← local_get L w R (by omega : a.length+b.length+t < w.length),
        ← local_get L v R h',hv,hw]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
    congr 1
    omega
  · intro hpos hint t ht
    rw [← local_get L w R (by omega :
      min v.length (x.length-L.length)+t < w.length),hw]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
        List.getElem?_append_left ht]
    congr 1
    omega
  · intro hpos hint t ht h'
    rw [List.length_append] at h'
    rw [← local_get L w R (by omega :
      min v.length (x.length+y.length-L.length)+t < w.length),hw]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
        List.getElem?_append_right ht]
    congr 1
    omega

theorem clip_two {L R u v w : List α} (h : Insert 2 u (L++v++R) (L++w++R)) :
    ∃ i y r, Split u v w i y r := by
  obtain ⟨x,y,z,a,b,hu,hv,hw⟩ := as_two h
  exact ⟨_,_,_,clip hu hv hw⟩

end Hughes
