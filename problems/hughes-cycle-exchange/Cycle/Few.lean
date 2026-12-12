import Cycle.Trials

/-!
# Which given minimum masks need a change of labels?

Any three consecutive turns with two free turns give an exact exchange.
If there are only two free turns in the entire mask, at most two trials
after the first one suffice.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

variable {α : Type} {g : Streams α}

def ExactMove (n : Nat) (g : Streams α) (h : Path) : Prop :=
  ∃ x y z, Triple n h x y z ∧ Minimal n g (swap h x y z)

def Active (n : Nat) (g : Streams α) (h : Path) (i : Nat) : Prop :=
  i ≤ n ∧ free g h i ∧ step h i = true

theorem next_through (hx : step h x = true) (hz : step h z = true) (lt : x < z) :
    ∃ i, i ≤ z ∧ Span h x i := by
  have hh := cost_mono h (show x+1 ≤ z from lt)
  rw [cost,hx,bit_true] at hh
  exact span_next hx (Nat.le_of_lt lt) (by unfold turns;rw [cost,hz,bit_true];omega)

theorem exact_at (hr : 3 ≤ turns n h) (hg : Coherent g) (hm : Minimal n g h)
    (hx : Active n g h x) (hz : Active n g h z) (lt : x < z)
    (hc : cost h z < cost h x + 3) : ExactMove n g h := by
  obtain ⟨_,ex,bx⟩ := hx
  obtain ⟨hn,ez,bz⟩ := hz
  obtain ⟨i,hi,hs⟩ := next_through bx bz lt
  by_cases he : i = z
  · subst i
    rcases hs.extend hn hr with ⟨k,ht⟩ | ⟨a,ht⟩
    · exact ⟨_,_,_,ht,ht.exact hg hm (Or.inl ⟨ex,ez⟩)⟩
    exact ⟨_,_,_,ht,ht.exact hg hm (Or.inr (Or.inl ⟨ex,ez⟩))⟩
  obtain ⟨j,hj,h₂⟩ := next_through hs.last bz (by omega : i < z)
  have heq : j = z := by
    by_cases hlt : j < z
    · have hhi := cost_mono h (show j+1 ≤ z from hlt)
      rw [cost,h₂.last,h₂.count,hs.count,bit_true] at hhi
      omega
    omega
  subst j
  have ht : Triple n h x i z := ⟨hs,h₂,hn⟩
  exact ⟨_,_,_,ht,ht.exact hg hm (Or.inr (Or.inr ⟨ex,ez⟩))⟩

theorem Only.direct (ho : Only n (free g h) h x z)
    (hr : 3 ≤ turns n h) (hg : Coherent g) (hm : Minimal n g h) : ExactMove n g h := by
  have hxz := ho.lt
  have hz := ho.le
  obtain ⟨i,hi,h₁⟩ := next_through ho.bx ho.bz hxz
  by_cases he : i = z
  · subst i
    exact exact_at hr hg hm ⟨by omega,ho.ex,ho.bx⟩ ⟨hz,ho.ez,ho.bz⟩ hxz
      (by rw [h₁.count];omega)
  obtain ⟨j,hj,h₂⟩ := next_through h₁.last ho.bz (by omega : i < z)
  by_cases he₂ : j = z
  · subst j
    exact exact_at hr hg hm ⟨by omega,ho.ex,ho.bx⟩ ⟨hz,ho.ez,ho.bz⟩ hxz
      (by rw [h₂.count,h₁.count];omega)
  have ht : Triple n h x i j := ⟨h₁,h₂,by omega⟩
  obtain ⟨k,hk,h₃⟩ := next_through h₂.last ho.bz (by omega : j < z)
  by_cases he₃ : k = z
  · subst k
    exact ⟨_,_,_,ht,hg.minimum_iff.mpr (ho.first_end ht h₃)⟩
  by_cases he₄ : free g (swap h x i j) (middle x i j)
  · have hn : ¬ free g h k := by
      intro hk'
      have := ho.all k (by omega) hk' h₃.last
      have := h₁.lt
      have := h₂.lt
      have := h₃.lt
      omega
    have ht' : Triple n h i j k := ⟨h₂,h₃,by omega⟩
    have hs := ht.two_trials h₃ hg ho.ex he₄ (by omega)
    exact ⟨_,_,_,ht',hg.minimum_iff.mpr
      (ho.next_live (hg.minimum_iff.mp hm) ht' h₁.lt (by omega) (fun h => hn (hs.mpr h)))⟩
  exact ⟨_,_,_,ht,hg.minimum_iff.mpr (ho.first_live ht (by omega) he₄)⟩

theorem three_active (hg : Coherent g) (hm : Minimal n g h) (hr : 3 ≤ turns n h)
    (hn : ¬ ExactMove n g h) :
    ∃ x y z, x < y ∧ y < z ∧ Active n g h x ∧ Active n g h y ∧ Active n g h z := by
  have hx : ∃ t, Active n g h t := by
    apply Classical.byContradiction
    intro he
    obtain ⟨x,y,z,ht⟩ := any_triple hr
    apply hn
    refine ⟨_,_,_,ht,hg.minimum_iff.mpr (sparse_least _ _ _ (middle x y z) ?_)⟩
    intro i hi ei bi
    by_cases ho : i < x ∨ z < i
    · exact False.elim (he ⟨i,hi,(ht.remote g i hi ho).mpr ei,(ht.outside_step ho).symm.trans bi⟩)
    exact ht.sole (by omega) (by omega) bi
  obtain ⟨x,h₁,hmin⟩ := firstCut hx
  obtain ⟨z,h₂,hmax⟩ := lastCut n hx (fun _ h => h.1)
  have hlt : x < z := by
    by_cases he : x < z
    · exact he
    obtain ⟨a,b,c,ht,ha,hc⟩ := turn_triple h₁.1 h₁.2.2 hr
    apply False.elim
    apply hn
    refine ⟨_,_,_,ht,hg.minimum_iff.mpr (sparse_least _ _ _ (middle a b c) ?_)⟩
    intro i hi ei bi
    by_cases ho : i < a ∨ c < i
    · have hi' : Active n g h i :=
        ⟨hi,(ht.remote g i hi ho).mpr ei,(ht.outside_step ho).symm.trans bi⟩
      have := hmin i hi'
      have := hmax i hi'
      omega
    exact ht.sole (by omega) (by omega) bi
  by_cases he : ∃ y, x < y ∧ y < z ∧ Active n g h y
  · obtain ⟨y,hy,hz,h₃⟩ := he
    exact ⟨x,y,z,hy,hz,h₁,h₃,h₂⟩
  have ho : Only n (free g h) h x z := by
    refine ⟨hlt,h₂.1,h₁.2.1,h₂.2.1,h₁.2.2,h₂.2.2,?_⟩
    intro i hi ei bi
    have ha : Active n g h i := ⟨hi,ei,bi⟩
    have := hmin i ha
    have := hmax i ha
    by_cases eq : i = x ∨ i = z
    · exact eq
    exact False.elim (he ⟨i,by omega,by omega,ha⟩)
  exact False.elim (hn (ho.direct hr hg hm))

theorem direct_small (hg : Coherent g) (hm : Minimal n g h)
    (hl : 3 ≤ turns n h) (hr : turns n h ≤ 6) : ExactMove n g h := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,y,z,xy,yz,hx,hy,hz⟩ := three_active hg hm hl hn
  have h₁ : cost h x + 3 ≤ cost h y :=
    Nat.le_of_not_gt (fun hlt => hn (exact_at hl hg hm hx hy xy hlt))
  have h₂ : cost h y + 3 ≤ cost h z :=
    Nat.le_of_not_gt (fun hlt => hn (exact_at hl hg hm hy hz yz hlt))
  have := cost_mono h (show z+1 ≤ n+1 from Nat.succ_le_succ hz.1)
  rw [cost,hz.2.2,bit_true] at this
  unfold turns at hr
  omega

end Hughes.Cycle
