import NextMoment.Defect

/-! An interface between physical spin variables and a graph on labelled occurrences. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {X : Type*} [DecidableEq X] [DecidableEq I] {l : V → X} {M₁ : Gas (X × I)}
  {b : X → ℝ} {w : E → ℝ} {a : X}

structure Represents (G : Cover V E I) (A : Finset E) (l : V → X) (w : E → ℝ)
    (M₁ : Gas (X × I)) (a : X) (b : X → ℝ) (U : Finset V) : Prop where
  mark : l G.a = a
  exactWeight : ∀ S ⊆ U, ∀ f : V → I,
    M₁.activity (b ∘ Prod.fst) (Gas.site l f) S = G.boltz A (b ∘ l) w S f

theorem Represents.mono (h : G.Represents A l w M₁ a b U) (hs : W ⊆ U) :
    G.Represents A l w M₁ a b W := ⟨h.mark,fun S hS => h.exactWeight S (hS.trans hs)⟩

variable [Fintype X] [Fintype I] [Fintype V]

theorem Represents.Zjet (h : G.Represents A l w M₁ a b U) (ht : T ⊆ U) :
    jet l (M₁.Z (b ∘ Prod.fst)) T = G.moment A (b ∘ l) w T := by
  rw [Gas.jet_Z _ _ _ G.x]
  exact sum_congr rfl (fun f _ => h.exactWeight T ht f)

theorem Represents.Njet (h : G.Represents A l w M₁ a b (insert G.a T)) (ha : G.a ∉ T) :
    jet l (M₁.N (b ∘ Prod.fst) a G.x) T =
    conv (G.clusterSum A (b ∘ l) w) (jet l (M₁.Z (b ∘ Prod.fst))) T := by
  rw [← h.mark,Gas.jet_N _ _ _ _ ha]
  simp_rw [h.exactWeight _ (Subset.refl _)]
  rw [mayer _ _ _ ha]
  apply sum_congr rfl
  intro S _
  rw [h.Zjet (sdiff_subset.trans (subset_insert ..))]

theorem Represents.mul_Njet (h : G.Represents A l w M₁ a b (insert G.a T)) (ha : G.a ∉ T)
    (Q : MvPolynomial X ℝ) :
    jet l (M₁.N (b ∘ Prod.fst) a G.x * Q) T =
    conv (G.clusterSum A (b ∘ l) w) (jet l (M₁.Z (b ∘ Prod.fst) * Q)) T := by
  rw [jet_mul,jet_mul,← conv_assoc]
  apply sum_congr rfl
  intro S hs
  have ht := mem_powerset.mp hs
  rw [(h.mono (insert_subset_insert _ ht)).Njet (not_mem_mono ht ha)]

variable {M₀ : Gas (X × Unit)}

def numerator (M₁ : Gas (X × I)) (M₀ : Gas (X × Unit)) (a : X) (x : I) (b : X → ℝ) :=
  M₀.N (b ∘ Prod.fst) a () * M₁.Z (b ∘ Prod.fst) -
    M₁.N (b ∘ Prod.fst) a x * M₀.Z (b ∘ Prod.fst)

def denominator (M₁ : Gas (X × I)) (M₀ : Gas (X × Unit)) (b : X → ℝ) :=
  M₁.Z (b ∘ Prod.fst) * M₀.Z (b ∘ Prod.fst)

theorem numerator_jet (h : G.Represents A l w M₁ a b (insert G.a T))
    (h₀ : G.base.Represents A l w M₀ a b (insert G.a T)) (ha : G.a ∉ T) :
    jet l (numerator M₁ M₀ a G.x b) T =
      conv (fun S => G.defect A (b ∘ l) w (insert G.a S)) (jet l (denominator M₁ M₀ b)) T := by
  rw [numerator,jet_sub,h.mul_Njet ha]
  have e := h₀.mul_Njet ha (M₁.Z (b ∘ Prod.fst))
  change jet l (M₀.N _ _ () * _) _ = _ at e
  rw [e,mul_comm (M₀.Z _),denominator,← conv_sub]
  apply sum_congr rfl
  intro S _
  rw [Pi.sub_apply,cluster_loss]

end Cover
end
end NextMoment
