import NoGap.Drops

/-!
# An upper bound for arbitrary binary shuffles

An output with d descents can always be made with d+1 slots, even
when neither source is ordered.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {a b u v w u' v' w' : List α} {k : Nat}

theorem Weave.split (h : Weave u v w) (he : w = a++b) :
    ∃ p q l r, u = p++q ∧ v = l++r ∧ Weave p l a ∧ Weave q r b := by
  induction h generalizing a with
  | empty =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨[],[],[],[],rfl,rfl,empty,empty⟩
  | @left u v w z hw ih =>
    cases a with
    | nil =>
      rw [List.nil_append] at he
      exact ⟨[],z::u,[],v,rfl,rfl,empty,he ▸ left z hw⟩
    | cons t a =>
      obtain ⟨rfl,h'⟩ := List.cons.inj he
      obtain ⟨p,q,l,r,h₁,h₂,hl,hr⟩ := ih h'
      exact ⟨z::p,q,l,r,by simp [h₁],h₂,left z hl,hr⟩
  | @right u v w z hw ih =>
    cases a with
    | nil =>
      rw [List.nil_append] at he
      exact ⟨[],u,[],z::v,rfl,rfl,empty,he ▸ right z hw⟩
    | cons t a =>
      obtain ⟨rfl,h'⟩ := List.cons.inj he
      obtain ⟨p,q,l,r,h₁,h₂,hl,hr⟩ := ih h'
      exact ⟨p,q,z::l,r,h₁,by simp [h₂],right z hl,hr⟩

theorem Weave.first_mem (h : Weave u v w) (hx : x ∈ u) : x ∈ w := by
  induction h with
  | empty => simp at hx
  | left z _ ih =>
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right ih)
  | right z _ ih => exact List.mem_cons.mpr (Or.inr (ih hx))

theorem Weave.run_output {n : Nat} (h : Weave u v (run x n)) :
    u = run x u.length ∧ v = run x v.length ∧ u.length+v.length = n := by
  have he := h.length
  rw [run_len] at he
  exact ⟨uniform fun _ hz => run_mem (h.first_mem hz),
    uniform fun _ hz => run_mem (h.swap.first_mem hz),he.symm⟩

theorem Weave.ordered_one (h : Weave u v w) (hw : Ordered x y w) : Insert 1 u v w := by
  obtain ⟨i,j,rfl⟩ := hw
  obtain ⟨p,q,l,r,rfl,rfl,hl,hr⟩ := h.split rfl
  obtain ⟨hp,hl',hi⟩ := hl.run_output
  obtain ⟨hq,hr',hj⟩ := hr.run_output
  have he : run x i++run y j = l++(p++q)++r := by
    rw [← hi,← hj,run_add,run_add,run_swap x p.length l.length,← hp,← hq,← hl',← hr']
    simp only [List.append_assoc]
  rw [he]
  exact one _ _ _

theorem prepend_base (h : Insert (k+1) u v w) (l : List α) :
    Insert (k+1) u (l++v) (l++w) := by
  cases h with
  | step a b rest =>
    simpa only [List.append_assoc] using Insert.step (l++a) b rest

theorem combine_one (h : Insert 1 u v w) (h' : Insert (k+1) u' v' w') :
    Insert (k+2) (u++u') (v++v') (w++w') := by
  obtain ⟨l,r,rfl,rfl⟩ := as_one h
  simpa only [List.append_assoc] using Insert.step l u (prepend_base h' r)

theorem Weave.upper [DecidableEq α] (h : Weave u v w) (hw : Binary x y w) :
    Insert (drops x y w+1) u v w := by
  generalize he : drops x y w = n
  induction n generalizing u v w with
  | zero => exact h.ordered_one (hw.ordered he)
  | succ n ih =>
    obtain ⟨a,b,ha,h₀,h₁⟩ := first_drop (show 0 < drops x y w by omega)
    rw [ha] at h hw ⊢
    obtain ⟨p,q,l,r,rfl,rfl,hl,hr⟩ := h.split rfl
    have hu : Binary x y (a++[y]) := fun z hz => hw z (List.mem_append.mpr (Or.inl hz))
    have hv : Binary x y (x::b) := fun z hz => hw z (List.mem_append.mpr (Or.inr hz))
    exact combine_one (hl.ordered_one (hu.ordered h₀)) (ih hr hv (by omega))

end Hughes.Gap
