import WernerHolevo.Cycle

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-! Graph schedules are built on points. Each point later becomes two vertices. -/

variable {X J : Type}

def Adjacent {k : ℕ} (a b : Fin k) := finRotate k a = b ∨ finRotate k b = a

def Near {k : ℕ} (f : Fin k → X) (x y : X) :=
  ∃ i j : Fin k, Adjacent i j ∧ f i = x ∧ f j = y

theorem Near.symm {k : ℕ} {f : Fin k → X} {x y : X} (h : Near f x y) : Near f y x := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  exact ⟨j,i,Or.symm hij,hj,hi⟩

def expand (E : X → X → Prop) (a b : X × Bool) : Prop := E a.1 b.1

/-- Space outside the five-point core and one distinguished cycle. -/
structure Outside (X : Type) where
  Y : Type
  [inst : Fintype Y]
  site : Y → X
  link : Y → Y → Prop
  fill : Feasible (expand link)

attribute [instance] Outside.inst

namespace Outside

def empty (X : Type) : Outside X where
  Y := Empty
  site := Empty.elim
  link := fun _ _ => False
  fill := Feasible.empty _

def ring {k : ℕ} (f : Fin k → X) (hk : 4 ≤ k) (he : k%2=0) : Outside X where
  Y := Fin k
  site := f
  link := Adjacent
  fill := Ports.even_cycle hk he

def squares [Fintype J] (f : J → Fin 4 → X) : Outside X where
  Y := J × Fin 4
  site i := f i.1 i.2
  link := copies J (@Adjacent 4)
  fill := by
    apply ((Ports.even_cycle (by decide : 4 ≤ 4) rfl).many J).along
      (Equiv.prodAssoc J (Fin 4) Bool)
    exact fun _ _ h => h

def merge (P Q : Outside X) : Outside X where
  Y := P.Y ⊕ Q.Y
  site := Sum.elim P.site Q.site
  link := disjoint P.link Q.link
  fill := by
    apply (P.fill.join Q.fill).along (Equiv.sumProdDistrib _ _ _)
    rintro ⟨(a|a),x⟩ ⟨(b|b),y⟩ h <;> exact h

def map {Z : Type} (f : X → Z) (P : Outside X) : Outside Z where
  Y := P.Y
  site := f ∘ P.site
  link := P.link
  fill := P.fill

def uses (P : Outside X) (x : X) : Prop := ∃ i, P.site i = x
def joins (P : Outside X) (x y : X) : Prop :=
  ∃ i j, P.link i j ∧ P.site i = x ∧ P.site j = y

theorem mergeL {P Q : Outside X} {x y : X} (h : P.joins x y) : (P.merge Q).joins x y := by
  obtain ⟨i,j,k,a,b⟩ := h
  exact ⟨.inl i,.inl j,k,a,b⟩

theorem mergeR {P Q : Outside X} {x y : X} (h : Q.joins x y) : (P.merge Q).joins x y := by
  obtain ⟨i,j,k,a,b⟩ := h
  exact ⟨.inr i,.inr j,k,a,b⟩

theorem joins_square [Fintype J] {f : J → Fin 4 → X} {i : J} {x y : X}
    (h : Near (f i) x y) : (squares f).joins x y := by
  obtain ⟨a,b,k,u,v⟩ := h
  exact ⟨(i,a),(i,b),⟨rfl,k⟩,u,v⟩

end Outside

structure Route (X : Type) where
  hole : Bool → X
  k : ℕ
  hk : 3 ≤ k
  path : Fin k → X
  rest : Outside X

namespace Route

variable (R : Route X)

def edge (x y : X) := Near R.path x y ∨ R.rest.joins x y

structure Full [Fintype X] : Prop where
  amount : 2 + R.k + Fintype.card R.rest.Y = Fintype.card X
  spreads : ∀ x, (∃ i, R.hole i = x) ∨ (∃ i, R.path i = x) ∨ R.rest.uses x

end Route

end WernerHolevo
