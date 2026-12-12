import NextMoment.Layers

/-! First detectable order and its support sums. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open MvPolynomial
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

structure First (G : Cover V E I) (A : Finset E) (d : ℕ) : Prop where
  lower : ∀ ⦃W : Finset V⦄, W.card < d → ∀ D, ¬ G.Failed W D
  witness : ∃ U, U.card = d ∧ (G.family A U).Nonempty

theorem First.min (h : G.First A d) (hu : U.card = d) : G.Minimum U := by
  intro W hw
  exact h.lower (hu ▸ hw)

theorem First.two (h : G.First A d) : 2 ≤ d := by
  obtain ⟨U,hu,D,hd⟩ := h.witness
  have hh := ((mem_family A).mp hd).2
  obtain ⟨v,hv,hn⟩ := hh.large G.a
  have he := card_erase_add_one hh.root
  have hp := card_pos.mpr (show (U.erase G.a).Nonempty from
    ⟨v,mem_erase.mpr ⟨hn,hv⟩⟩)
  omega

def totalMass (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :=
  ∑ U ∈ regions G.a d, G.mass P A U

def totalNext (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :=
  ∑ U ∈ regions G.a d, G.nextTerm P A U

def totalMargin (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :=
  ∑ U ∈ regions G.a d, G.margin P A U * G.mass P A U

def diagonal (G : Cover V E I) (P : Parameters E) (A : Finset E) (d : ℕ) :=
  uniform V (G.response A P d)

theorem First.foot (h : G.First A d) (hm : m ∈ (G.response A P d).support) (hd : m.degree ≤ d) :
    d ≤ (footprint G.a m).card := by
  by_contra! hsmall
  exact mem_support_iff.mp hm (response_vanish P A hd (h.lower hsmall))

theorem First.vanish (h : G.First A d) {n : ℕ} (hn : n+1 < d) :
    PowerSeries.coeff ℝ n (G.diagonal P A d) = 0 := by
  rw [diagonal,uniform_coeff _ n ∅ (by simp),sum_empty]
  intro m hm he
  have hh := h.foot P hm (by omega)
  have := footprint_bound G.a m
  omega

theorem singles_mass (G : Cover V E I) (P : Parameters E) (A : Finset E) {n d : ℕ}
    (hn : n ≤ d+1) :
    (∑ m ∈ singles G.a n, coeff m (G.response A P d)) = G.totalMass P A n := by
  rw [single_sum]
  exact sum_congr rfl fun U hu => response_key P A
    ((mem_regions.mp hu).1.le.trans hn) (mem_regions.mp hu).2

theorem First.leading (h : G.First A d) :
    PowerSeries.coeff ℝ (d-1) (G.diagonal P A d) = G.totalMass P A d := by
  have hh := h.two
  rw [diagonal,uniform_coeff _ (d-1) (singles G.a d),singles_mass G P A (by omega)]
  · intro m hm
    have := (singles_spec.mp hm).1
    omega
  · intro m hm he
    have hf := h.foot P hm (by omega)
    have := footprint_bound G.a m
    exact singles_spec.mpr ⟨by omega,by omega⟩

end Cover
end
end NextMoment
