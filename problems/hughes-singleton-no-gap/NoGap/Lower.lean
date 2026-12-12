import NoGap.Drops

/-!
# Lower bound from descents

With both sources ordered, a drop inside one base-piece/inserted-piece
pair precludes a second drop immediately after it.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {a b u v w : List α} {n : Nat} [DecidableEq α]

private theorem at_most_one (h : Weave u v w) (hu : Ordered x y (b++u))
    (hv : Ordered x y (a++v)) (hxy : x ≠ y) :
    seam x y a b + seam x y (a++b) w ≤ 1 := by
  unfold seam
  split
  next h₁ =>
    split
    next h₂ =>
      obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp h₁.2
      have hy : y ∈ b := by
        have hh := h₂.1
        rw [ht] at hh ⊢
        have he : (x::t).getLast? = some y := by simpa [List.getLast?_append] using hh
        exact List.mem_of_getLast? he
      obtain ⟨z,hz⟩ := List.head?_eq_some_iff.mp h₂.2
      have hx := h.source (x:=x) (by simp [hz])
      exact False.elim (hx.elim (hu.after_y hxy hy)
        (hv.after_y hxy (List.mem_of_getLast? h₁.1)))
    next => omega
  next => split <;> omega

theorem lower (h : Insert n u v w) (hu : Ordered x y u)
    (hv : Ordered x y v) (hxy : x ≠ y) : drops x y w ≤ n := by
  induction h with
  | zero v => rw [hv.zero hxy]; omega
  | step a b rest ih =>
    have hh := at_most_one (Weave.from_insert rest) hu hv hxy
    have hr := ih hu.cut.2 hv.cut.2
    rw [← List.append_assoc,drops_append,drops_append,hu.cut.1.zero hxy,hv.cut.1.zero hxy]
    omega

end Hughes.Gap
