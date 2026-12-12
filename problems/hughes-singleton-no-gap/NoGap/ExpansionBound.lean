import NoGap.Expansion
import NoGap.Cost

/-!
# The cost forced by enlarged gaps

Each non-x letter before the marker is forced to be a base letter.
It separates the starts contributed by the gaps on either side.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {v w : List α} {a b d p : Nat} {m n : Mask α}

theorem mask_focus (hw : showWord m = v++x::w) :
    ∃ l r c, m = l++(c,x)::r ∧ showWord l = v ∧ showWord r = w := by
  induction v generalizing m with
  | nil =>
    cases m with
    | nil => simp at hw
    | cons h m =>
      obtain ⟨c,z⟩ := h
      change z::showWord m = x::w at hw
      obtain ⟨rfl,rfl⟩ := List.cons.inj hw
      exact ⟨[],m,c,rfl,rfl,rfl⟩
  | cons y v ih =>
    cases m with
    | nil => simp at hw
    | cons h m =>
      obtain ⟨c,z⟩ := h
      change z::showWord m = y::(v++x::w) at hw
      obtain ⟨rfl,hh⟩ := List.cons.inj hw
      obtain ⟨l,r,i,rfl,rfl,rfl⟩ := ih hh
      exact ⟨(c,z)::l,r,i,rfl,rfl,rfl⟩

theorem mask_last (hw : showWord m = v++[x]) :
    ∃ l c, m = l++[(c,x)] ∧ showWord l = v := by
  obtain ⟨l,r,c,rfl,rfl,hr⟩ := mask_focus hw
  have hh := congrArg List.length hr
  simp at hh
  subst r
  exact ⟨l,c,rfl,rfl⟩

theorem starts_positive (h : ins m ≠ []) : 0 < starts false m := by
  induction m with
  | nil => exact False.elim (h rfl)
  | cons g m ih =>
    obtain ⟨b,x⟩ := g
    cases b
    · simpa [starts,toll] using ih h
    · simp [starts,toll]; omega

theorem starts_cut (b : Bool) (m n : Mask α) (z : α) :
    starts b (m++(false,z)::n) = starts b m + starts false n := by
  induction m generalizing b with
  | nil => simp [starts,toll]
  | cons h m ih =>
    obtain ⟨c,x⟩ := h
    simp [starts,ih,Nat.add_assoc]

theorem gap_length (hz : z ≠ x) (h : run x a++z::v = run x b++z::w) :
    a = b ∧ v = w := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ b =>
      rw [run_succ] at h
      exact False.elim (hz (List.cons.inj h).1)
  | succ a ih =>
    rw [run_succ] at h
    cases b with
    | zero => exact False.elim (hz (List.cons.inj h.symm).1)
    | succ b =>
      rw [run_succ x b] at h
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

theorem Expansion.lower (h : Expansion x v w p d) (hw : showWord m = w)
    (hv : base m = v) (hu : ∀ z ∈ ins m, z=x) (hn : ins n ≠ []) :
    d+1 ≤ starts false (m++n) := by
  induction h generalizing m with
  | last =>
    exact starts_positive (by simp [ins] at hn ⊢; simp [hn])
  | @gap v w p d a b z hz h ih =>
    obtain ⟨l,r,c,rfl,hl,hr⟩ := mask_focus hw
    cases c with
    | true => exact False.elim (hz (hu _ (by simp [ins])))
    | false =>
      have hh : base l ++ z :: base r = run x a++z::v := by simpa [base] using hv
      have hh' : base l = run x (base l).length := by
        have hw' := mask_weave l
        rw [hl] at hw'
        obtain ⟨_,he,_⟩ := hw'.run_output
        exact he
      rw [hh'] at hh
      obtain ⟨ha,hv'⟩ := gap_length hz hh
      have hgap : occupied b ≤ starts false l := by
        by_cases hb : b=0
        · simp [occupied,hb]
        · rw [occupied,if_neg hb]
          apply starts_positive
          intro h₀
          have ht := mask_size l
          have ht' := congrArg List.length hl
          simp [h₀,ha] at ht ht'
          omega
      have ht := ih hr hv' (fun t ht => hu t (by simp [ins] at ht ⊢; exact Or.inr ht))
      rw [List.append_assoc,List.cons_append,starts_cut]
      omega

end Hughes.Gap
