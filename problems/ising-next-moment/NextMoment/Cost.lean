import NextMoment.Insertion
import NextMoment.Degree
import Mathlib.Tactic.Ring

/-! For a minimal support a weighted split bound with a removable-edge correction. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

open scoped Classical in
def removable (G : Cover V E I) (U : Finset V) (D : Finset E) :=
  D.filter fun i => G.Failed U (D.erase i)

theorem mem_removable :
    e ∈ G.removable U D ↔ e ∈ D ∧ G.Failed U (D.erase e) := by
  classical
  exact mem_filter

theorem extras_removable (h : G.Failed U L) (hs : L ⊆ D) (ho : G.On U D) :
    D \ L ⊆ G.removable U D := by
  intro i hi
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hi
  refine mem_removable.mpr ⟨hd,h.enlarge ?_ (ho.mono (erase_subset ..))⟩
  intro j hj
  exact mem_erase.mpr ⟨fun he => hn (he ▸ hj),hs hj⟩

theorem local_count (h : G.Failed U L) (hm : G.Minimum U) (hu : u ∈ U)
    (hs : L ⊆ D) (ho : G.On U D) :
    G.factor u * (G.options D u).card ≤
      2 ^ G.adjusted L u + 2 * (G.star (G.removable U D) u).card := by
  apply (extension_cost h hm hu ho hs).trans
  exact Nat.add_le_add (weighted_options_le ..)
    (Nat.mul_le_mul_left _ (card_le_card (star_mono (extras_removable h hs ho))))

def cost (G : Cover V E I) (b : V → ℝ) (U : Finset V) (D : Finset E) :=
  ∑ v ∈ U, b v * ((G.factor v : ℝ) * (G.options D v).card)

def excess (G : Cover V E I) (b : V → ℝ) (U : Finset V) (D : Finset E) :=
  ∑ v ∈ U, b v * (G.star (G.removable U D) v).card

private theorem local_real (h : G.Failed U L) (hm : G.Minimum U) (hu : u ∈ U)
    (hs : L ⊆ D) (ho : G.On U D) (hc : L.card = U.card)
    (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    b * ((G.factor u : ℝ) * (G.options D u).card) ≤
      (4*b + (4 * (G.adjusted L u : ℝ) - 8)) +
      2 * (b * (G.star (G.removable U D) u).card) := by
  have bound : (G.factor u : ℝ) * (G.options D u).card ≤
      2 ^ G.adjusted L u + 2 * (G.star (G.removable U D) u).card := by
    exact_mod_cast local_count h hm hu hs ho
  have hh := mul_le_mul_of_nonneg_left bound h0
  have e : G.adjusted L u = 2 ∨ G.adjusted L u = 3 := by
    have := adjusted_min h hm hu
    have := adjusted_max h hm hu hc
    omega
  rcases e with e|e <;> rw [e] at hh ⊢ <;> norm_num at hh ⊢ <;> linarith

theorem split_bound (h : G.Failed U D) (hm : G.Minimum U) (b : V → ℝ)
    (hb : ∀ v ∈ U, 0 ≤ b v ∧ b v ≤ 1) :
    G.cost b U D ≤
      4 * (U.card + 1 : ℝ) - 4 * (∑ v ∈ U, (1-b v)) + 2 * G.excess b U D := by
  obtain ⟨L,hs,hl,hc⟩ := h.skeleton
  have hh := sum_le_sum (s := U) (fun u hu =>
    local_real hl hm hu hs h.edges hc (b u) (hb u hu).1 (hb u hu).2)
  apply hh.trans
  have hs : ∑ v ∈ U, (G.adjusted L v : ℝ) = 2*(U.card : ℝ)+1 := by
    exact_mod_cast (adjusted_sum hl).trans (by rw [hc])
  unfold excess
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hs,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Cover
end
end NextMoment
