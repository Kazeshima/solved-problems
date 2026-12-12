import NoGap.ExpansionBound

/-!
# Counting starts with the roles reversed

Every enlarged gap containing a base x before an inserted non-x
letter forces a start in that gap or at the next letter. Leaving
the first gap untouched provides a further start. A final excess x
counts too if an inserted letter still has to follow.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {v w : List α} {a b d p t : Nat} {m n : Mask α}

theorem separated_start (c : Bool) (hm : base m ≠ []) (hn : ins n ≠ []) :
    1 ≤ starts c (m++n) := by
  induction m generalizing c with
  | nil => exact False.elim (hm rfl)
  | cons g m ih =>
    obtain ⟨b,x⟩ := g
    cases b
    · have h₁ : ins (m++n) ≠ [] := by simp [ins] at hn ⊢; simp [hn]
      have h₂ := starts_positive h₁
      simp only [List.cons_append,starts]
      omega
    · have := ih true hm
      simp only [List.cons_append,starts]
      omega

theorem starts_mark (b : Bool) (m n : Mask α) (z : α) :
    starts b (m++(true,z)::n) = starts b (m++[(true,z)]) + starts true n := by
  induction m generalizing b with
  | nil => simp [starts]
  | cons h m ih =>
    obtain ⟨c,x⟩ := h
    simp [starts,ih,Nat.add_assoc]

private theorem split_dual (hz : z ≠ x) (hw : showWord m = run x (a+b)++z::w)
    (hu : ins m = run x a++z::v) (hv : ∀ t ∈ base m, t=x) :
    ∃ l r, m = l++(true,z)::r ∧ (base l).length = b ∧
      showWord r = w ∧ ins r = v ∧ ∀ t ∈ base r, t=x := by
  obtain ⟨l,r,c,rfl,hl,hr⟩ := mask_focus hw
  cases c with
  | false => exact False.elim (hz (hv z (by simp [base])))
  | true =>
    have hh : ins l ++ z :: ins r = run x a++z::v := by simpa [ins] using hu
    have hh' : ins l = run x (ins l).length := by
      have hw' := mask_weave l
      rw [hl] at hw'
      exact hw'.run_output.1
    rw [hh'] at hh
    obtain ⟨ha,hu'⟩ := gap_length hz hh
    refine ⟨l,r,rfl,?_,hr,hu',fun t ht => hv t (by simp [base] at ht ⊢; exact Or.inr ht)⟩
    have ht := mask_size l
    have ht' := congrArg List.length hl
    simp at ht'
    omega

theorem Expansion.dual_lower (h : Expansion x v w p d) (c : Bool)
    (hw : showWord m = w++run x t) (hu : ins m = v)
    (hv : ∀ z ∈ base m, z=x) (hn : t=0 ∨ t=1 ∧ ins n ≠ []) :
    d+t ≤ starts c (m++n) := by
  induction h generalizing m c with
  | last a p =>
    rcases hn with rfl|⟨rfl,hn⟩
    · omega
    · apply separated_start c _ hn
      intro he
      have hh := mask_size m
      have hh' := congrArg List.length hw
      simp [hu,he] at hh hh'
      omega
  | @gap v w p d a b z hz h ih =>
    rw [List.append_assoc,List.cons_append] at hw
    obtain ⟨l,r,rfl,hl,hr,hu',hv'⟩ := split_dual hz hw hu hv
    have hgap : occupied b ≤ starts c (l++[(true,z)]) := by
      by_cases hb : b=0
      · simp [occupied,hb]
      · rw [occupied,if_neg hb]
        exact separated_start c (fun h => hb (by rw [← hl,h]; rfl)) (by simp [ins])
    have ht := ih true hr hu' hv'
    rw [List.append_assoc,List.cons_append,starts_mark]
    omega

/-- The gap before the first non-x letter is untouched. -/
def FreeFirst (x : α) (v w : List α) (p d : Nat) :=
  ∃ a z l r, z ≠ x ∧ v = run x a++z::l ∧ w = run x a++z::r ∧ Expansion x l r p d

theorem FreeFirst.expansion (h : FreeFirst x v w p d) : Expansion x v w p d := by
  obtain ⟨a,z,l,r,hz,rfl,rfl,hh⟩ := h
  simpa [occupied] using hh.gap a 0 z hz

theorem FreeFirst.lower (h : FreeFirst x v w p d)
    (hw : showWord m = w++run x t) (hu : ins m = v)
    (hv : ∀ z ∈ base m, z=x) (hn : t=0 ∨ t=1 ∧ ins n ≠ []) :
    d+t+1 ≤ starts false (m++n) := by
  obtain ⟨a,z,u,s,hz,rfl,rfl,hh⟩ := h
  rw [List.append_assoc,List.cons_append] at hw
  obtain ⟨l,r,rfl,_,hr,hu',hv'⟩ := split_dual (a:=a) (b:=0) hz hw hu hv
  have ht := hh.dual_lower true hr hu' hv' hn
  have h₁ := starts_positive (m:=l++[(true,z)]) (by simp [ins])
  rw [List.append_assoc,List.cons_append,starts_mark]
  omega

end Hughes.Gap
