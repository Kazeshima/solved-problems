import NoGap.Weave

/-!
# Descents in a binary output

A descent is the factor yx, with x and y distinct. Splitting at the
first descent gives a nondecreasing prefix. We work over an arbitrary
ambient alphabet, explicitly restricting the letters where needed.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {a b u v w : List α}

def Binary (x y : α) (w : List α) := ∀ z ∈ w, z = x ∨ z = y

theorem Ordered.binary (h : Ordered x y w) : Binary x y w := by
  obtain ⟨_,_,rfl⟩ := h
  intro z hz
  exact (List.mem_append.mp hz).imp run_mem run_mem

theorem Ordered.after_y (h : Ordered x y (a++b)) (hxy : x ≠ y) (hy : y ∈ a) :
    x ∉ b := by
  intro hx
  obtain ⟨i,j,he⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨t,ht,_⟩|⟨t,_,ht⟩
  · exact hxy (run_mem (n:=i) (x:=x) (z:=y) (by rw [ht]; simp [hy])).symm
  · exact hxy (run_mem (n:=j) (x:=y) (z:=x) (by rw [ht]; simp [hx]))

theorem Weave.binary (h : Weave u v w) (hu : Binary x y u) (hv : Binary x y v) :
    Binary x y w :=
  fun z hz => (h.source hz).elim (hu z) (hv z)

variable [DecidableEq α]

def drops (x y : α) : List α → Nat
  | [] => 0
  | z::w => drops x y w + if z = y ∧ w.head? = some x then 1 else 0

def seam (x y : α) (a b : List α) :=
  if a.getLast? = some y ∧ b.head? = some x then 1 else 0

theorem drops_append (x y : α) (a b : List α) :
    drops x y (a++b) = drops x y a + drops x y b + seam x y a b := by
  induction a with
  | nil => simp [drops,seam]
  | cons z a ih =>
    cases a with
    | nil => simp [drops,seam]
    | cons t a =>
      rw [List.cons_append,drops,ih,show drops x y (z::t::a) = drops x y (t::a) +
        if z = y ∧ (t::a).head? = some x then 1 else 0 by rfl]
      have hs : seam x y (z::t::a) b = seam x y (t::a) b := by simp [seam]
      rw [hs,List.cons_append,List.head?_cons,List.head?_cons]
      omega

theorem drops_middle (x y : α) (a b c : List α) :
    drops x y b ≤ drops x y (a++b++c) := by
  rw [drops_append,drops_append]
  omega

theorem first_drop (hh : 0 < drops x y w) :
    ∃ a b, w = (a++[y])++(x::b) ∧ drops x y (a++[y]) = 0 ∧
      drops x y w = drops x y (x::b)+1 := by
  induction w with
  | nil => simp [drops] at hh
  | cons z w ih =>
    by_cases h : z = y ∧ w.head? = some x
    · obtain ⟨rfl,hx⟩ := h
      obtain ⟨b,rfl⟩ := List.head?_eq_some_iff.mp hx
      exact ⟨[],b,rfl,by simp [drops],by simp [drops]⟩
    rw [drops,if_neg h] at hh
    obtain ⟨a,b,he,h₀,h₁⟩ := ih (by omega)
    refine ⟨z::a,b,by simp [he],?_,?_⟩
    · have hp : (a++[y]).head? = w.head? := by
        cases a <;> simp [he]
      rw [List.cons_append,drops,hp,if_neg h,h₀]
    · rw [drops,if_neg h,h₁]

theorem Ordered.zero (h : Ordered x y w) (hxy : x ≠ y) : drops x y w = 0 := by
  by_cases hn : 0 < drops x y w
  · obtain ⟨a,b,he,_⟩ := first_drop hn
    rw [he] at h
    exact False.elim (h.after_y hxy (by simp) (by simp))
  · omega

theorem Binary.ordered (h : Binary x y w) (hh : drops x y w = 0) : Ordered x y w := by
  apply ordered_of_no_yx h
  intro l r he
  rw [he] at hh
  have ht := drops_middle x y l [y,x] r
  have hp : drops x y [y,x] = 1 := by simp [drops]
  omega

end Hughes.Gap
