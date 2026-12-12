import Marker.Witness
import Marker.BaseCertificate

/-!
# Consequences of a missing degree

Apply the one-sided construction in both directions. The only possible
obstruction has equal flanking letters, zero adjacent x-gaps, a central
gap of length at most one, and no spare x in either source segment.
-/

namespace Hughes.Gap
variable {α : Type} {x y z t : α} {a b v : List α} {p q c d e k : Nat}

def Missing (x y : α) (p q : Nat) (v : List α) (k : Nat) :=
  ¬ Attained (run x p++[y]++run x q) v k

/-- With the marker in the base, reserve one non-x letter on each
side and construct a degree one higher than in the other orientation. -/
def offset (rev : Bool) : Nat := if rev then 1 else 0

def Target (rev : Bool) (x y : α) (p q : Nat) (v : List α) (k : Nat) :=
  if rev then Attained v (run x p++[y]++run x q) (k+1)
  else Attained (run x p++[y]++run x q) v k

def Absent (rev : Bool) (x y : α) (p q : Nat) (v : List α) (k : Nat) :=
  ¬ Target rev x y p q v k

variable {rev : Bool}

theorem Absent.flip (h : Absent rev x y p q (frame x a z c t b) (d+e+2)) :
    Absent rev x y q p (frame x b t c z a) (e+d+2) := by
  intro hh
  apply h
  cases rev <;> simp only [Target] at hh ⊢
  · simpa [Nat.add_comm e d] using hh.reverse
  · simpa [Nat.add_comm e d] using hh.reverse

variable [DecidableEq α]

theorem target_side {i j f : Nat} (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : d+offset rev ≤ other x a) (hb : e+offset rev ≤ other x b) (hq : e < q)
    (hi : f ≤ i) (hj : k ≤ j) (hc : i+j=c+f+k) (hne : i ≠ c)
    (hleft : Blocked x y c z a j i k) (hright : Blocked x y c t b i j f) :
    Target rev x y (d+f) (q+k) (frame x a z c t b) (d+e+2) := by
  cases rev
  · exact single_side hz ht hy ha hb hq hi hj hc hne hleft hright
  · exact single_base hz ht hy ha hb hq hi hj hc hne hleft hright

theorem target_triple (hy : y ≠ x) (ha : d+offset rev ≤ other x a)
    (hb : e+offset rev ≤ other x b) (hp : d < p) (hq : e < q)
    (hl : a.getLast? = some x) (hr : b.getLast? = some x) :
    Target rev x y p q (frame x a y 0 y b) (d+e+2) := by
  cases rev
  · exact triple hy ha hb hp hq hl hr
  · exact triple_base hy ha hb hp hq hl hr

namespace Absent

theorem choices (h : Absent rev x y p q (frame x a z c t b) (d+e+2))
    (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : d+offset rev ≤ other x a) (hb : e+offset rev ≤ other x b) (hp : d < p) (hq : e < q) :
    (z=y ∧ c=0 ∧ a.getLast? = some x) ∨ (t=y ∧ b.getLast? ≠ some x) := by
  apply Classical.byContradiction
  intro hn
  apply h
  let f := p-d
  have hf : 0 < f := by unfold f; omega
  have hl : Blocked x y c z a 0 (c+f) 0 := by
    by_cases hz' : z=y
    · by_cases hc : c=0
      · right; right; right
        exact ⟨fun h₀ => hn (Or.inl ⟨hz',hc,h₀⟩),by omega⟩
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl hz'
  have hr : Blocked x y c t b (c+f) 0 f := by
    by_cases ht' : t=y
    · right; right; left
      exact ⟨Classical.byContradiction fun h₀ => hn (Or.inr ⟨ht',h₀⟩),rfl⟩
    · exact Or.inl ht'
  have hh := target_side (rev:=rev) hz ht hy ha hb hq (by omega : f ≤ c+f)
    (Nat.le_refl 0) (by omega) (by omega) hl hr
  rwa [show d+f = p by unfold f; omega] at hh

theorem tight (h : Absent rev x y p q (frame x a z c t b) (d+e+2))
    (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : d+offset rev ≤ other x a) (hb : e+offset rev ≤ other x b) (hp : d < p) (hq : e < q)
    (hl : a.getLast? ≠ some x) (hr : b.getLast? ≠ some x) : q = e+1 := by
  by_cases hq' : q=e+1
  · exact hq'
  apply False.elim
  apply h
  let f := p-d
  have hf : 0 < f := by unfold f; omega
  have h₁ : Blocked x y c z a 1 (c+f) 1 :=
    Or.inr (Or.inr (Or.inr ⟨hl,by omega⟩))
  have h₂ : Blocked x y c t b (c+f) 1 f :=
    Or.inr (Or.inr (Or.inr ⟨hr,by omega⟩))
  have hh := target_side (rev:=rev) hz ht hy ha hb (by omega : e < q-1) (by omega : f ≤ c+f)
    (Nat.le_refl 1) (by omega) (by omega) h₁ h₂
  rwa [show d+f = p by unfold f; omega,Nat.sub_add_cancel (by omega : 1 ≤ q)] at hh

theorem necessary (h : Absent rev x y p q (frame x a z c t b) (d+e+2))
    (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : d+offset rev ≤ other x a) (hb : e+offset rev ≤ other x b) (hp : d < p) (hq : e < q) :
    p=d+1 ∧ q=e+1 ∧ z=y ∧ t=y ∧ a.getLast? ≠ some x ∧ b.getLast? ≠ some x ∧ c ≤ 1 := by
  have h₁ := h.choices hz ht hy ha hb hp hq
  have h₂ := h.flip.choices ht hz hy hb ha hq hp
  have hh : z=y ∧ t=y ∧ a.getLast? ≠ some x ∧ b.getLast? ≠ some x := by
    rcases h₁ with ⟨rfl,rfl,hl⟩|⟨ht',hr⟩ <;> rcases h₂ with
      ⟨rfl,hc,hr'⟩|⟨hz',hl'⟩
    · exact False.elim (h (target_triple (rev:=rev) hy ha hb hp hq hl hr'))
    · exact False.elim (hl' hl)
    · exact False.elim (hr hr')
    · exact ⟨hz',ht',hl',hr⟩
  obtain ⟨rfl,rfl,hl,hr⟩ := hh
  have he := h.flip.tight ht ht hy hb ha hq hp hr hl
  have he' := h.tight ht ht hy ha hb hp hq hl hr
  refine ⟨he,he',rfl,rfl,hl,hr,?_⟩
  by_cases hc : c ≤ 1
  · exact hc
  apply False.elim
  apply h
  have h₃ : Blocked x t c t a c 1 0 :=
    Or.inr (Or.inr (Or.inr ⟨hl,by omega⟩))
  have h₄ : Blocked x t c t b 1 c 1 :=
    Or.inr (Or.inl (by omega))
  rw [he]
  exact target_side (rev:=rev) ht ht hy ha hb hq (Nat.le_refl 1) (Nat.zero_le c)
    (by omega) (by omega) h₃ h₄

end Absent

theorem Missing.necessary (h : Missing x y p q (frame x a z c t b) (d+e+2))
    (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : d ≤ other x a) (hb : e ≤ other x b) (hp : d < p) (hq : e < q) :
    p=d+1 ∧ q=e+1 ∧ z=y ∧ t=y ∧ a.getLast? ≠ some x ∧ b.getLast? ≠ some x ∧ c ≤ 1 :=
  Absent.necessary (rev:=false) h hz ht hy ha hb hp hq

end Hughes.Gap
