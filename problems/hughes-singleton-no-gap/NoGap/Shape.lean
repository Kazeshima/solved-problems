import NoGap.Weave

/-!
# Pairs admitting only degree one

Here a marker may be any single letter. All the classes are written
with the inserted word first. The terminal and initial marker classes
are reverses of one another.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {p q c d : Nat}

def AllOne (u v : List α) := ∀ w, Weave u v w → Insert 1 u v w

def Stalled (u v : List α) := ∀ w, Insert 2 u v w → Insert 1 u v w

inductive Shape : List α → List α → Prop
  | short (u v : List α) (h : u.length ≤ 1) : Shape u v
  | emptyBase (u : List α) : Shape u []
  | uniform (x : α) (p n : Nat) : Shape (run x p) (run x n)
  | marker (x y : α) (p q n : Nat) : Shape (run x p++[y]++run x q) (run x n)
  | pair (x y : α) (hxy : x ≠ y) (c d : Nat) (hc : 0 < c) (hd : 0 < d) :
      Shape [x,y] (run x c++run y d)
  | terminal (x y : α) (hxy : x ≠ y) (p c : Nat)
      (hp : 1 < p) (hc : 0 < c) (hs : p ≤ c+1) :
      Shape (run x p++[y]) (run x c++[y])
  | initial (x y : α) (hxy : x ≠ y) (q d : Nat)
      (hq : 1 < q) (hd : 0 < d) (hs : q ≤ d+1) :
      Shape ([x]++run y q) ([x]++run y d)

theorem Stalled.reverse (h : Stalled u v) : Stalled u.reverse v.reverse := by
  intro w hw
  have h' : Insert 2 u v w.reverse := by simpa using reverse_two hw
  simpa only [List.reverse_reverse] using reverse_one (h w.reverse h')

theorem AllOne.reverse (h : AllOne u v) : AllOne u.reverse v.reverse := by
  intro w hw
  have h' : Weave u v w.reverse := by simpa using hw.reverse
  simpa only [List.reverse_reverse] using reverse_one (h w.reverse h')

theorem single_marker (h : Weave (run x p++[y]++run x q) (run x c) w) :
    ∃ i j, i+j=c ∧ w = run x (p+i)++[y]++run x (q+j) := by
  obtain ⟨l,r,s,t,hv,hw,hl,hr⟩ := h.marker rfl
  obtain ⟨hh,hj,hs⟩ := split_run hv.symm
  have h₁ : s = run x (p+l.length) := (show Weave (run x p) (run x l.length) s by
    rw [← hh]; exact hl).same
  have h₂ : t = run x (q+r.length) := (show Weave (run x q) (run x r.length) t by
    rw [← hj]; exact hr).same
  exact ⟨l.length,r.length,hs,by rw [hw,h₁,h₂]⟩

theorem single_marker_one (x y : α) (p q c : Nat) :
    AllOne (run x p++[y]++run x q) (run x c) := by
  intro w hw
  obtain ⟨i,j,rfl,h⟩ := single_marker hw
  rw [h,run_add,run_add,run_add,run_swap x p i]
  simpa only [List.append_assoc] using one (run x i) (run x j) (run x p++[y]++run x q)

theorem at_end (h : Weave (run x p++[y]) (run x c) w) :
    ∃ i j, i+j=c ∧ w = run x (p+i)++[y]++run x j := by
  have h' : Weave (run x p++[y]++run x 0) (run x c) w := by simpa using h
  simpa only [Nat.zero_add] using single_marker h'

private theorem terminal_fit (x y : α) {a b : Nat} (ha : p ≤ a) (he : a+b = p+c) :
    Insert 1 (run x p++[y]) (run x c++[y]) (run x a++[y]++run x b++[y]) := by
  let i := a-p
  have ea : a = i+p := by unfold i; omega
  have ec : c = i+b := by unfold i; omega
  rw [ea,ec,run_add,run_add]
  simpa only [List.append_assoc] using one (run x i) (run x b++[y]) (run x p++[y])

theorem same_last {a b : List α} (he : a++[x] = b++[y]) :
    x = y ∧ a = b := by
  have hx : x = y := by
    simpa only [List.getLast?_concat,Option.some.injEq] using congrArg List.getLast? he
  subst y
  exact ⟨rfl,List.append_cancel_right he⟩

theorem terminal_one (x y : α) (hs : p ≤ c+1) :
    AllOne (run x p++[y]) (run x c++[y]) := by
  intro w hw
  have hl := hw.length
  simp only [List.length_append,run_len,List.length_cons,List.length_nil] at hl
  obtain ⟨z,t,rfl⟩ := last_split w (by omega)
  rcases hw.last_source with ⟨s,h,h'⟩|⟨s,h,h'⟩
  · obtain ⟨rfl,rfl⟩ := same_last h
    obtain ⟨i,j,hi,hz⟩ := at_end h'.swap
    rw [hz]
    by_cases ha : p ≤ c+i
    · exact terminal_fit x _ ha (by omega)
    have h₁ : i = 0 := by omega
    have h₂ : j = p := by omega
    rw [h₁,h₂,Nat.add_zero]
    simpa only [List.append_nil,List.append_assoc] using
      one (run x c++[y]) [] (run x p++[y])
  · obtain ⟨rfl,rfl⟩ := same_last h
    obtain ⟨i,j,hi,hz⟩ := at_end h'
    rw [hz]
    exact terminal_fit x _ (by omega) (by omega)

theorem pair_one (x y : α) (hv : Ordered x y v) : AllOne [x,y] v := by
  intro w hw
  obtain ⟨l,s,u,t,he,he',hl,hr⟩ := hw.marker (a:=[]) (x:=x) (b:=[y]) rfl
  obtain ⟨k,r,h₁,h₂⟩ := as_one hr.one_letter
  rw [he,h₁] at hv
  obtain ⟨i,j,hk⟩ := hv.cut.2.cut.1
  have ha : [x]++run x i = run x i++[x] := run_swap x 1 i
  have hb : run y j++[y] = [y]++run y j := run_swap y j 1
  have hc : [x]++k++[y] = run x i++[x,y]++run y j := by
    rw [hk,← List.append_assoc,ha,List.append_assoc _ (run y j),hb]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [he,h₁,he',hl.empty_left,h₂]
  have hw' : l++[x]++(k++[y]++r) = (l++run x i)++[x,y]++(run y j++r) := by
    have h' := congrArg (fun z => l++z++r) hc
    simpa only [List.append_assoc] using h'
  rw [hw',hk]
  simpa only [List.append_assoc] using one (l++run x i) (run y j++r) [x,y]

theorem Shape.all_one (h : Shape u v) : AllOne u v := by
  cases h with
  | short u v ht =>
    intro w hw
    cases u with
    | nil =>
      rw [hw.empty_left]
      simpa using one [] v []
    | cons x u =>
      cases u with
      | nil => exact hw.one_letter
      | cons => simp at ht
  | emptyBase u =>
    intro w hw
    rw [hw.swap.empty_left]
    simpa using one [] [] u
  | uniform x p c =>
    intro w hw
    rw [hw.same,run_add]
    simpa using one [] (run x c) (run x p)
  | marker x y p q c => exact single_marker_one x y p q c
  | pair x y _ c d _ _ => exact pair_one x y ⟨c,d,rfl⟩
  | terminal x y _ _ _ _ _ hs => exact terminal_one x y hs
  | initial x y _ _ _ _ _ hs =>
    simpa using (terminal_one y x hs).reverse

end Hughes.Gap
