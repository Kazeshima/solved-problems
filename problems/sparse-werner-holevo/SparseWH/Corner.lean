import SparseWH.Shape

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Five

namespace Family

variable (D : Family) {a b c d e : V} {i j : Idx}

/-- A row with two off-diagonal entries forces the square and singleton. -/
theorem corner (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e)
    (hd : i ∈ D.S b d) (he : i ∈ D.S b e) :
    ∃ a c, D.Box i a b c d e := by
  obtain ⟨c,hc,hcd,hce⟩ := D.intersect de (D.change_side hd) (D.change_side he)
  have hL := D.two hd he de
  have hR := D.two (D.change_side hcd) (D.change_side hce) de
  have hD := D.two (D.change_side hd) hcd (Ne.symm hc)
  have hE := D.two (D.change_side he) hce (Ne.symm hc)
  have cd : c ≠ d := by
    intro eq
    have := D.flip (D.change_side hd)
    rw [← eq,hR] at this
    simp [eq,be,bd] at this
  have ce : c ≠ e := by
    intro eq
    have := D.flip (D.change_side he)
    rw [← eq,hR] at this
    simp [eq,bd,be] at this
  obtain ⟨a,p⟩ := complete hc.symm bd be cd ce de
  have ht (x : V) (hx : i ∈ D.S a x) : x=a := by
    have hh := D.flip (D.change_side hx)
    rcases p.all x with rfl|rfl|rfl|rfl|rfl
    · rfl
    · simp [hL,p.ad,p.ae] at hh
    · simp [hR,p.ad,p.ae] at hh
    · simp [hD,p.ab,p.ac] at hh
    simp [hE,p.ab,p.ac] at hh
  have hw := D.sole ht
  have ha : i ∈ D.S a a := (D.mem _ _ _).mpr (by
    intro he
    simp [he] at hw)
  refine ⟨a,c,p,?_,hL,hR,hD,hE⟩
  ext x
  rw [mem_singleton,D.bind]
  exact ⟨ht _,fun hx => hx.symm ▸ ha⟩

theorem matching_or_box (i : Idx) : D.Matching i ∨ ∃ a, D.HasBox i a := by
  by_cases h : D.Matching i
  · exact Or.inl h
  unfold Matching at h
  push_neg at h
  obtain ⟨b,d,e,bd,be,hd,he,de⟩ := h
  obtain ⟨a,c,hc⟩ := D.corner bd be de hd he
  exact Or.inr ⟨a,b,c,d,e,hc⟩

theorem no_double (hi : D.Matching i) (ab : a ≠ b) (ha : i ∈ D.S a b)
    (hac : a ≠ c) (hb : b ≠ c) : i ∉ D.S a c :=
  fun hc => hb (hi ab hac ha hc)

theorem swap (hi : D.Matching i) (ha : i ∉ D.S a a) :
    ∃ b, a≠b ∧ i ∈ D.S a b ∧ Complex.normSq (D.U i a b) = 1 := by
  have hh := (D.good i).gram a a
  rw [pick_yes rfl] at hh
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero (hh.symm ▸ (one_ne_zero : (1:ℂ) ≠ 0))
  have h : i ∈ D.S a b := (D.mem _ _ _).mpr (fun e => hb (by simp [e]))
  have hab : a ≠ b := fun e => ha (e.symm ▸ h)
  refine ⟨b,hab,h,D.sole ?_⟩
  intro c hc
  have hac : a ≠ c := fun e => ha (e.symm ▸ hc)
  exact hi hac hab hc h

end Family

end Five

end SparseWH
