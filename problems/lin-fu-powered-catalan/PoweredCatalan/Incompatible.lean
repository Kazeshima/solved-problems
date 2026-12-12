import PoweredCatalan.Inversions

/-! The two refinements are genuinely different. -/

namespace PoweredCatalan
open Finset

theorem bad_example : [1,3,4,2] ∈ perms 4 ∧ rmin [1,3,4,2] = 2 ∧
    asc [1,3,4,2] = 2 ∧
    2 ∈ (records [1,3,4,2]).filter (· < riseTop 5 [1,3,4,2]) := by
  refine ⟨mem_perms.mpr ⟨?_,?_⟩,by decide,by decide,by decide⟩
  · exact .cons 1 (List.perm_middle (a:=2) (l₁:=[3,4]) (l₂:=[]))
  · rw [avoid_cons,avoid_cons,avoid_cons]
    refine ⟨?_,?_,?_,avoid_one⟩
    · intro a b h ha
      have hh := h.eq_of_length rfl
      have he := (List.cons.inj hh).1
      omega
    · intro a b h
      have hh := h.length_le
      simp at hh
    · intro a b h
      have hh := h.length_le
      simp at hh

theorem incompatible (e : Word) (he : e ∈ inversions 4) (hz : e.count 0 = 2)
    (hr : rep e = 2) : 2 ∉ early e := by
  classical
  intro hh
  have ha : Active 1 e := by
    obtain ⟨j,hj,h⟩ := mem_image.mp hh
    have hu : j = 1 := by omega
    subst j
    exact (mem_filter.mp hj).2
  have hv : 1 ∈ e ∧ ¬ [1,1].Sublist e := ⟨ha.1,ha.2 _ le_rfl⟩
  obtain ⟨hl,hd,_⟩ := mem_inversions.mp he
  clear hh ha he
  match e with
  | [a,b,c,d] =>
    simp only [Bound] at hd
    have h0 : a = 0 := by omega
    have h1 : b = 0 ∨ b = 1 := by omega
    have h2 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    have h3 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    subst a
    clear hd hl
    revert hz hr hv
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl|rfl <;>
      rcases h3 with rfl|rfl|rfl|rfl <;> decide
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl

end PoweredCatalan
