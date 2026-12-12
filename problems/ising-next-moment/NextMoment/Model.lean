import NextMoment.Quotient

/-! A model on occurrences of vertex labels. An unnamed bond has weight minus one. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {Y B : Type*} [DecidableEq Y] [DecidableEq B] {F : Cover Y B I}
  {l : Y → V} {o : B → Option E} {J H : Finset B} {y z : Y} {k : B} {R₀ : Finset Y}

structure Model (G : Cover V E I) (A : Finset E) (F : Cover Y B I) (J : Finset B)
    (l : Y → V) (o : B → Option E) : Prop where
  mark : l F.a = G.a
  sheet : F.x = G.x
  ordinary : ∀ i ∈ J, ∀ e, o i = some e →
    e ∈ A ∧ l (F.l i) = G.l e ∧ l (F.r i) = G.r e ∧ F.lift i = G.lift e
  hard : ∀ i ∈ J, o i = none → l (F.l i) = l (F.r i) ∧ F.lift i = Equiv.refl _
  ord_complete : ∀ y z : Y, ∀ e ∈ A, l y = G.l e → l z = G.r e →
    ∃! k, k ∈ J ∧ F.l k = y ∧ F.r k = z ∧ o k = some e
  hard_complete : ∀ y z : Y, y ≠ z → l y = l z →
    ∃ k ∈ J, o k = none ∧ ((F.l k = y ∧ F.r k = z) ∨ (F.l k = z ∧ F.r k = y))

theorem Model.base (h : G.Model A F J l o) : G.base.Model A F.base J l o := by
  refine ⟨h.mark,rfl,?_,?_,h.ord_complete,h.hard_complete⟩
  · intro i hi e he
    obtain ⟨h₁,h₂,h₃,_⟩ := h.ordinary i hi e he
    exact ⟨h₁,h₂,h₃,rfl⟩
  · exact fun i hi e => ⟨(h.hard i hi e).1,rfl⟩

theorem Model.id (G : Cover V E I) (A : Finset E) : G.Model A G A _root_.id some := by
  refine ⟨rfl,rfl,?_,by simp,?_,?_⟩
  · intro i hi e he
    cases he
    exact ⟨hi,rfl,rfl,rfl⟩
  · intro y z e he hl hr
    exact ⟨e,⟨he,hl.symm,hr.symm,rfl⟩,fun i hi => Option.some.inj hi.2.2.2⟩
  · exact fun _ _ h e => False.elim (h e)

def slotWeights (o : B → Option E) (w : E → ℝ) (i : B) :=
  (o i).elim (-1) w

variable [DecidableEq I]

def pairFactor (G : Cover V E I) (w : E → ℝ) (p q : V × I) (e : E) :=
  if p.1 = G.l e ∧ q.1 = G.r e then
    1 + (if q.2 = G.lift e p.2 then w e else 0)
  else 1

def gas (G : Cover V E I) (A : Finset E) (w : E → ℝ) : Gas (V × I) where
  pair p q := ∏ e ∈ A, G.pairFactor w p q e
  diag p := by
    apply prod_eq_one
    intro i _
    exact if_neg (fun h => G.loopless i (h.1.symm.trans h.2))

theorem pair_eq (G : Cover V E I) (A : Finset E) (w : E → ℝ) (p q : V × I) :
    (G.gas A w).pair p q = ∏ e ∈ A, G.pairFactor w p q e := rfl

end Cover
end
end NextMoment
