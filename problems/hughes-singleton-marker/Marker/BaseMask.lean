import Marker.Certificate

/-!
# Cutting at a base marker

A base marker separates the two groups of inserted runs. Their costs
therefore add, even if one of the two projections is empty.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {l r u v w s t : List α} {p q i j : Nat} {m : Mask α}

theorem insert_concat (h : Insert i l u s) (h' : Insert j r v t) :
    Insert (i+j) (l++r) (u++v) (s++t) := by
  induction h with
  | zero a =>
    cases h' with
    | zero => exact Insert.zero _
    | step b c rest => simpa using prepend_base (Insert.step b c rest) a
  | step a b rest ih =>
    rw [Nat.succ_add]
    simpa only [List.append_assoc] using Insert.step a b ih

theorem base_join (h : Insert i l (run x p) s) (h' : Insert j r (run x q) t) (y : α) :
    Insert (i+j) (l++r.reverse) (run x p++[y]++run x q) (s++y::t.reverse) := by
  simpa using insert_concat (append_base h [y]) (reverse_insert h')

theorem base_focus (hv : base m = l++y::r) :
    ∃ a b, m = a++(false,y)::b ∧ base a = l ∧ base b = r := by
  induction m generalizing l with
  | nil => simp [base] at hv
  | cons g m ih =>
    obtain ⟨c,z⟩ := g
    cases c with
    | true =>
      obtain ⟨a,b,rfl,rfl,rfl⟩ := ih hv
      exact ⟨(true,z)::a,b,rfl,rfl,rfl⟩
    | false =>
      cases l with
      | nil =>
        change z::base m = y::r at hv
        obtain ⟨rfl,rfl⟩ := List.cons.inj hv
        exact ⟨[],m,rfl,rfl,rfl⟩
      | cons t l =>
        change z::base m = t::(l++y::r) at hv
        obtain ⟨rfl,he⟩ := List.cons.inj hv
        obtain ⟨a,b,rfl,rfl,rfl⟩ := ih he
        exact ⟨(false,z)::a,b,rfl,rfl,rfl⟩

theorem base_split (hu : ins m = v) (hv : base m = run x p++[y]++run x q)
    (hw : showWord m = w) :
    ∃ a b : Mask α, base a = run x p ∧ base b = run x q ∧
      v = ins a++(ins b).reverse ∧ w = showWord a++y::(showWord b).reverse ∧
      starts false m = starts false a + starts false b := by
  obtain ⟨a,b,rfl,ha,hb⟩ := base_focus (y:=y) (l:=run x p)
    (r:=run x q) (by simpa using hv)
  have he := starts_rev false y b
  rw [starts_cut] at he
  refine ⟨a,b.reverse,ha,?_,?_,?_,?_⟩
  · simpa [base] using congrArg List.reverse hb
  · simpa [ins] using hu.symm
  · simpa using hw.symm
  · simpa [starts,toll,starts_cut] using congrArg (starts false a + ·) he.symm

theorem base_expansion (h : base m = run x p) :
    ∃ d, Expansion x (ins m) (showWord m) p d := by
  have he := (mask_weave m).swap
  rw [h] at he
  exact he.expand

end Hughes.Gap
