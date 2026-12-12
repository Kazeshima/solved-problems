import Singleton.Vectors

/-!
# Three inserted runs and four ways to merge a pair

No hypothesis is made about the position of the insertion in a
possible one-slot representation of a successor.
-/

namespace Hughes.Separation
variable {α : Type} {L a P b Q c R : List α}

def minimum (L a P b Q c R : List α) :=
  Exact 3 (a++b++c) (L++(P++Q)++R) (L++(a++P++b++Q++c)++R)

def descent (L a P b Q c R : List α) :=
  let u := a++b++c
  let v := L++(P++Q)++R
  Exact 2 u v (L++(P++(a++b)++Q++c)++R) ∨
  Exact 2 u v (L++(a++b++P++Q++c)++R) ∨
  Exact 2 u v (L++(a++P++Q++(b++c))++R) ∨
  Exact 2 u v (L++(a++P++(b++c)++Q)++R)

theorem exchange_cases (L a P b Q c R : List α) :
    descent L a P b Q c R ∨ FourDegrees L a P b Q c R 1 1 1 1 := by
  let u := a++b++c
  let v := L++(P++Q)++R
  by_cases hn : descent L a P b Q c R
  · exact Or.inl hn
  right
  have hh : ∀ w, Insert 2 u v w → (Exact 2 u v w → descent L a P b Q c R) → Exact 1 u v w := by
    intro w h hf
    apply exact_one
    apply Classical.byContradiction
    intro h₁
    exact hn (hf (exact_two h h₁))
  constructor
  · refine hh _ ?_ (fun h => Or.inl h)
    simpa only [u,v,List.append_assoc] using two (L++P) Q R (a++b) c
  · refine hh _ ?_ (fun h => Or.inr (Or.inl h))
    simpa only [u,v,List.append_assoc] using two L (P++Q) R (a++b) c
  · refine hh _ ?_ (fun h => Or.inr (Or.inr (Or.inl h)))
    simpa only [u,v,List.append_assoc] using two L (P++Q) R a (b++c)
  · refine hh _ ?_ (fun h => Or.inr (Or.inr (Or.inr h)))
    simpa only [u,v,List.append_assoc] using two L P (Q++R) a (b++c)

theorem minimum.noncommuting (h : minimum L a P b Q c R) :
    a++P≠P++a ∧ P++b≠b++P ∧ c++Q≠Q++c := by
  have hh : ¬Insert 2 (a++b++c) (L++(P++Q)++R) (L++(a++P++b++Q++c)++R) :=
    fun h₂ => by have := h.2.2 2 (by decide) h₂; omega
  refine ⟨?_,?_,?_⟩
  · intro he
    apply hh
    rw [he]
    simpa only [List.append_assoc] using two (L++P) Q R (a++b) c
  · intro he
    apply hh
    rw [List.append_assoc a P,he]
    simpa only [List.append_assoc] using two L (P++Q) R (a++b) c
  · intro he
    apply hh
    rw [List.append_assoc (a++P++b) Q,←he]
    simpa only [List.append_assoc] using two L P (Q++R) a (b++c)

theorem minimum.positive (h : minimum L a P b Q c R) :
    0<a.length ∧ 0<b.length ∧ 0<c.length ∧ 0<P.length ∧ 0<Q.length := by
  obtain ⟨h₁,h₂,h₃⟩ := h.noncommuting
  have hh : ∀ x y : List α, x++y≠y++x → 0<x.length ∧ 0<y.length := by
    intro x y he
    cases x <;> cases y <;> simp_all
  exact ⟨(hh _ _ h₁).1,(hh _ _ h₂).2,(hh _ _ h₃).1,(hh _ _ h₁).2,(hh _ _ h₃).2⟩

end Hughes.Separation
