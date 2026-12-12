import Singleton.Period

/-!
# Period defects and the three forced contacts

The word u has one change of phase, w has three. Every place where
periodicity breaks in w must meet at least one of the two inserted runs.
All arithmetic is on half-open intervals, with zero-based positions.
-/

namespace Hughes
variable {α : Type} {u v w : List α} {f : Nat → Option α}
  {p q H J K D i y r : Nat}

def Stable (f : Nat → Option α) (s : Nat) := ∀ t, f (s+t) = f t

theorem Stable.add {a b : Nat} (ha : Stable f a) (hb : Stable f b) :
    Stable f (a+b) := by
  intro t
  rw [Nat.add_assoc,ha,hb]

theorem Stable.sub {a b : Nat} (ha : Stable f a) (hb : Stable f b) (h : b ≤ a) :
    Stable f (a-b) := by
  intro t
  rw [← hb (a-b+t),show b+(a-b+t) = a+t by omega,ha]

def Defect (f : Nat → Option α) (p q x : Nat) : Prop :=
  x < p ∧ f (q+x) ≠ f x

def Break (w : List α) (p z : Nat) : Prop := w[z]? ≠ w[z+p]?

/-- D denotes the length of Q. All four capital lengths are multiples of p. -/
structure Pattern (u v w : List α) (f : Nat → Option α) (p q H J K D : Nat) : Prop where
  shape : 0 < p ∧ 0 < q ∧ q < p ∧ p ≤ H ∧ p ≤ J ∧ p ≤ K ∧ p ≤ D ∧
    v.length = K+D ∧ u.length+q = H+J
  sp : Stable f p
  sH : Stable f H
  sJ : Stable f J
  sK : Stable f K
  sD : Stable f D
  period : ∀ s, 0 < s → s < p → (∀ t < p, f (s+t) = f t) → False
  border : ∀ x, Defect f p q x → q+x < p
  base : ∀ t, t < v.length → v[t]? = f t
  left : ∀ t, t < H → u[t]? = f t
  right : ∀ t, t < J → u[H-q+t]? = f t
  band₁ : ∀ t, t < H → w[t]? = f t
  band₂ : ∀ t, H ≤ t → t < H+K → w[t]? = f (q+t)
  band₃ : ∀ t, H+K ≤ t → t < H+K+D → w[t]? = f t
  band₄ : ∀ t, H+K+D ≤ t → t < u.length+v.length → w[t]? = f (q+t)

private theorem extrema (P : Nat → Prop) (n : Nat) (he : ∃ t, t < n ∧ P t) :
    ∃ a b, a < n ∧ P a ∧ b < n ∧ P b ∧
      ∀ t, t < n → P t → a ≤ t ∧ t ≤ b := by
  induction n with
  | zero => obtain ⟨_,h,_⟩ := he; omega
  | succ n ih =>
    by_cases h : ∃ t, t < n ∧ P t
    · obtain ⟨a,b,ha,h₁,hb,h₂,h₃⟩ := ih h
      by_cases hn : P n
      · refine ⟨a,n,by omega,h₁,by omega,hn,?_⟩
        intro t ht hp
        by_cases he : t = n
        · omega
        · have := h₃ t (by omega) hp
          omega
      · refine ⟨a,b,by omega,h₁,by omega,h₂,?_⟩
        intro t ht hp
        by_cases he : t = n
        · exact False.elim (hn (he ▸ hp))
        · exact h₃ _ (by omega) hp
    · obtain ⟨t,ht,hp⟩ := he
      have ht' : t = n := by
        apply Classical.byContradiction
        intro hn
        exact h ⟨t,by omega,hp⟩
      refine ⟨t,t,ht,hp,ht,hp,?_⟩
      intro i hi hx
      by_cases he : i = n
      · omega
      · exact False.elim (h ⟨i,by omega,hx⟩)

namespace Pattern
variable (m : Pattern u v w f p q H J K D)
include m

theorem endpoints : ∃ a b, Defect f p q a ∧ Defect f p q b ∧
    ∀ x, Defect f p q x → a ≤ x ∧ x ≤ b := by
  have he : ∃ t, t < p ∧ f (q+t) ≠ f t := by
    apply Classical.byContradiction
    intro hn
    have := m.shape
    apply m.period q (by omega) (by omega)
    intro t ht
    apply Classical.byContradiction
    exact fun h => hn ⟨t,ht,h⟩
  obtain ⟨a,b,h₁,h₂,h₃,h₄,h⟩ := extrema (fun t => f (q+t) ≠ f t) p he
  exact ⟨a,b,⟨h₁,h₂⟩,⟨h₃,h₄⟩,fun x hx => h x hx.1 hx.2⟩

theorem last (t : Nat) (ht : t < p) : u[u.length-p+t]? = f t := by
  have := m.shape
  rw [show u.length-p+t = H-q+(J-p+t) by omega,m.right _ (by omega),
    m.sJ.sub m.sp (by omega)]

theorem inserted_break {x : Nat} (hx : Defect f p q x) : Break u p (H-p+x) := by
  have := m.shape
  have hb := m.border x hx
  unfold Break
  rw [m.left _ (by omega),show H-p+x+p = H-q+(q+x) by omega,
    m.right _ (by omega),m.sH.sub m.sp (by omega)]
  exact Ne.symm hx.2

theorem left_break {x : Nat} (hx : Defect f p q x) : Break w p (H-p+x) := by
  have := m.shape
  have hb := m.border x hx
  unfold Break
  rw [m.band₁ _ (by omega),m.band₂ _ (by omega) (by omega),
    m.sH.sub m.sp (by omega),show q+(H-p+x+p) = H+(q+x) by omega,m.sH]
  exact Ne.symm hx.2

theorem mid_break {x : Nat} (hx : Defect f p q x) : Break w p (H+K-p+x) := by
  have := m.shape
  have hb := m.border x hx
  unfold Break
  have sm := m.sH.add m.sK
  rw [m.band₂ _ (by omega) (by omega), m.band₃ _ (by omega) (by omega),
    show q+(H+K-p+x) = H+K-p+(q+x) by omega,sm.sub m.sp (by omega),
    show H+K-p+x+p = H+K+x by omega,sm]
  exact hx.2

theorem right_break {x : Nat} (hx : Defect f p q x) : Break w p (H+K+D-p+x) := by
  have := m.shape
  have hb := m.border x hx
  unfold Break
  have sb := (m.sH.add m.sK).add m.sD
  rw [m.band₃ _ (by omega) (by omega),m.band₄ _ (by omega) (by omega),
    sb.sub m.sp (by omega),show q+(H+K+D-p+x+p) = H+K+D+(q+x) by omega,sb]
  exact Ne.symm hx.2

/-- At least one contact is forced even when a run crosses the boundary of
the local word. The inequalities still make sense for an empty slot. -/
theorem touch {w' : List α} (s : Split u v w' i y r) {z : Nat} (hz : Break w' p z)
    (ht : z+p < u.length+v.length) :
    (i ≤ z+p ∧ z < i+r) ∨ (y+r ≤ z+p ∧ z < y+u.length) := by
  have := s.cuts
  have hs := s.stop
  have hr := s.size
  by_cases h : z+p < i
  · exfalso
    apply hz
    rw [s.front z (by omega),s.front (z+p) h,m.base _ (by omega),m.base _ (by omega),
      Nat.add_comm z p,m.sp]
  by_cases h₁ : z < i+r
  · exact Or.inl ⟨by omega,h₁⟩
  by_cases h₂ : z+p < y+r
  · exfalso
    apply hz
    rw [show z+p = r+(p+(z-r)) by omega,s.middle _ (by omega) (by omega),
      show z = r+(z-r) by omega,s.middle _ (by omega) (by omega),
      m.base _ (by omega),m.base _ (by omega),m.sp,Nat.add_sub_cancel_left]
  by_cases h₃ : z < y+u.length
  · exact Or.inr ⟨by omega,h₃⟩
  exfalso
  apply hz
  rw [show z+p = u.length+(p+(z-u.length)) by omega,s.back _ (by omega) (by omega),
    show z = u.length+(z-u.length) by omega,s.back _ (by omega) (by omega),
    m.base _ (by omega),m.base _ (by omega),m.sp,Nat.add_sub_cancel_left]

end Pattern
end Hughes
