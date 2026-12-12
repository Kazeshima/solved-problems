import WernerHolevo.Ports

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Ports

def addMark (u v : Mark) : Mark := ⟨u.freq + v.freq,u.angle + v.angle⟩

theorem vertex_add (t z u v) : vertexPhase t z (addMark u v) =
    vertexPhase t z u * vertexPhase t z v := by
  simp only [vertexPhase,addMark,layer_add,pow_add]
  ring

theorem vertex_unit {z} (t) (hz : UnitPhase z) (u) : UnitPhase (vertexPhase t z u) :=
  (layer_unit _ _).mul (hz.pow _)

structure Network (X : Type) where
  turn : X ≃ X
  separated : ∀ i, turn (turn i) ≠ i
  base : X → Mark
  step : X → Mark

namespace Network

variable {X : Type} (P : Network X)

def node (a : X × Bool) : Mark := if a.2 then P.step a.1 else ⟨0,0⟩

def paint (a b : X × Bool) :=
  addMark (P.base a.1) (addMark (P.node a) (P.node b))

def edge (e : X × Bool × Bool) : (X × Bool) × (X × Bool) :=
  ((e.1,e.2.1),(P.turn e.1,e.2.2))

def label (e : X × Bool × Bool) := P.paint (P.edge e).1 (P.edge e).2

def arrow (a b : X × Bool) := (P.paint a b).tint (sign b.2 / 2)

theorem arrow_live (a b : X × Bool) : (P.arrow a b).live :=
  Mark.tint_live _ (div_ne_zero (sign_unit _).ne (by norm_num))

theorem no_loop {i j : X} (h : P.turn i = j) : i ≠ j := by
  intro hi
  subst j
  apply P.separated i
  exact (congrArg P.turn hi.symm).trans hi.symm

theorem no_back {i j : X} (h : P.turn i = j) : P.turn j ≠ i := by
  subst j
  exact P.separated i

variable [DecidableEq X]

def chart (a b : X × Bool) : Slot :=
  if P.turn a.1 = b.1 then P.arrow a b else
    if P.turn b.1 = a.1 then P.arrow b a else Slot.empty

theorem symm (a b : X × Bool) : P.chart a b = P.chart b a := by
  by_cases h : P.turn a.1 = b.1
  · simp [chart,h,P.no_back h]
  simp [chart,h]

theorem present (a b : X × Bool) (h : P.turn a.1 = b.1 ∨ P.turn b.1 = a.1) :
    (P.chart a b).live := by
  rcases h with h|h
  · rw [chart, if_pos h]
    exact P.arrow_live _ _
  rw [P.symm, chart, if_pos h]
  exact P.arrow_live _ _

def waves (t z) (i : X) := vertexPhase t z (P.base i)
def wavesAt (t z) (a : X × Bool) := vertexPhase t z (P.node a)

theorem forward (t z) {a b : X × Bool} (h : P.turn a.1 = b.1) :
    (P.chart a b).atPhase t z =
      scatter (wire P.turn (P.waves t z)) a b * P.wavesAt t z a * P.wavesAt t z b := by
  rw [chart, if_pos h]
  have e : (P.arrow a b).atPhase t z = (sign b.2 / 2) * vertexPhase t z (P.paint a b) := by
    simp [arrow, Slot.atPhase, Mark.tint, vertexPhase, mul_assoc]
  rw [e,paint,vertex_add,vertex_add]
  simp only [scatter, wire, h, ↓reduceIte, if_neg (P.no_back h), waves, wavesAt]
  ring

theorem value (t z) (a b : X × Bool) :
    (P.chart a b).atPhase t z =
      scatter (wire P.turn (P.waves t z)) a b * P.wavesAt t z a * P.wavesAt t z b := by
  by_cases h : P.turn a.1 = b.1
  · exact P.forward t z h
  by_cases k : P.turn b.1 = a.1
  · rw [P.symm, P.forward t z k]
    unfold scatter
    ring
  simp [chart,h,k,scatter,wire]

theorem directed (a b : X × Bool) (h : P.turn a.1 = b.1) :
    ∃ k u, Same a b (P.edge k).1 (P.edge k).2 ∧
      P.chart a b = (P.label k).tint u ∧ 4 * (u * conj u) = 1 + pick (a = b) := by
  have hn : a ≠ b := fun he => P.no_loop h (congrArg Prod.fst he)
  refine ⟨(a.1,a.2,b.2),sign b.2 / 2,?_,?_,?_⟩
  · exact Or.inl ⟨rfl, by simp [edge,h]⟩
  · simp [chart,h,label,edge,arrow]
  rw [pick_no hn]
  rw [map_div₀, map_ofNat]
  cases hb : b.2 <;> norm_num [sign]

def drawing [Fintype X] : Painting P.label P.edge where
  chart := P.chart
  symm := P.symm
  gram := by
    intro t z hz
    simp_rw [P.value]
    exact ((scatter_good P.turn (P.waves t z)
      (fun _ => vertex_unit t hz _)).gauge (P.wavesAt t z) (fun _ => vertex_unit t hz _)).gram
  source := by
    intro a b hab
    by_cases h : P.turn a.1 = b.1
    · exact P.directed a b h
    by_cases k : P.turn b.1 = a.1
    · obtain ⟨i,u,he,hu,hw⟩ := P.directed b a k
      refine ⟨i,u,?_,(P.symm _ _).trans hu,by simpa [eq_comm] using hw⟩
      rcases he with ⟨e,f⟩|⟨e,f⟩
      · exact Or.inr ⟨f,e⟩
      exact Or.inl ⟨f,e⟩
    simp [chart,h,k] at hab

end Network
end Ports

end WernerHolevo
