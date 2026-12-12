import Singleton.Blocks

/-!
# Runs and two-block words

All words are lists over an arbitrary alphabet. Neither an order nor
decidable equality on that alphabet is required.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {m n : Nat}

def run (x : α) (n : Nat) := List.replicate n x

@[simp] theorem run_zero (x : α) : run x 0 = [] := rfl
@[simp] theorem run_one (x : α) : run x 1 = [x] := rfl
@[simp] theorem run_len (x : α) (n : Nat) : (run x n).length = n :=
  List.length_replicate

@[simp] theorem run_reverse (x : α) (n : Nat) : (run x n).reverse = run x n :=
  List.reverse_replicate

theorem run_succ (x : α) (n : Nat) : run x (n+1) = x :: run x n :=
  List.replicate_succ

theorem run_add (x : α) (m n : Nat) : run x (m+n) = run x m ++ run x n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,run_succ,ih,run_succ,List.cons_append]

theorem run_end (x : α) (n : Nat) : run x (n+1) = run x n ++ [x] := by
  rw [run_add,run_one]

theorem run_swap (x : α) (m n : Nat) : run x m ++ run x n = run x n ++ run x m := by
  rw [← run_add,← run_add,Nat.add_comm]

theorem run_mem {z : α} (hz : z ∈ run x n) : z = x :=
  (List.mem_replicate.mp hz).2

theorem uniform (h : ∀ z ∈ u, z = x) : u = run x u.length := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    rw [List.length_cons,run_succ]
    rw [h z (by simp),← ih (fun a ha => h a (by simp [ha]))]

theorem split_run (h : u++v = run x n) :
    u = run x u.length ∧ v = run x v.length ∧ u.length+v.length = n := by
  have he := congrArg List.length h
  rw [List.length_append,run_len] at he
  refine ⟨uniform ?_,uniform ?_,he⟩
  · intro z hz
    exact run_mem (x:=x) (n:=n) (by rw [← h]; simp [hz])
  · intro z hz
    exact run_mem (x:=x) (n:=n) (by rw [← h]; simp [hz])

theorem commute_letter (h : u++[x] = [x]++u) : u = run x u.length := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    change z :: (u++[x]) = x :: z :: u at h
    obtain ⟨rfl,he⟩ := List.cons.inj h
    rw [List.length_cons,run_succ,← ih he]

theorem last_split (u : List α) (hu : 0 < u.length) : ∃ a x, u = a++[x] := by
  cases h : u.reverse with
  | nil =>
    have := congrArg List.length h
    simp at this
    simp [this] at hu
  | cons x a => exact ⟨a.reverse,x,List.reverse_eq_cons_iff.mp h⟩

theorem extend_right {a b d e : List α} (he : a++b = d++e) (h : a.length ≤ d.length) :
    ∃ t, d = a++t ∧ b = t++e := by
  rcases List.append_eq_append_iff.mp he with h'|⟨t,ht,he'⟩
  · exact h'
  have := congrArg List.length ht
  rw [List.length_append] at this
  have hn := List.eq_nil_of_length_eq_zero (by omega : t.length = 0)
  exact ⟨[],by simp [ht,hn],by simpa [hn] using he'.symm⟩

def Ordered (x y : α) (w : List α) := ∃ i j, w = run x i ++ run y j

theorem Ordered.cut (h : Ordered x y (u++v)) : Ordered x y u ∧ Ordered x y v := by
  obtain ⟨i,j,he⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨t,h₁,h₂⟩|⟨t,h₁,h₂⟩
  · have hh := split_run h₁.symm
    exact ⟨⟨u.length,0,by simpa using hh.1⟩,⟨t.length,j,by rw [h₂,← hh.2.1]⟩⟩
  · have hh := split_run h₂.symm
    exact ⟨⟨i,t.length,by rw [h₁,← hh.1]⟩,⟨0,v.length,by simpa using hh.2.1⟩⟩

theorem ordered_of_no_yx (h : ∀ z ∈ w, z = x ∨ z = y)
    (hn : ∀ l r, w ≠ l++[y,x]++r) : Ordered x y w := by
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons z w ih =>
    obtain ⟨i,j,he⟩ := ih (fun a ha => h a (by simp [ha]))
      (fun l r hl => hn (z::l) r (by simp [hl]))
    rcases h z (by simp) with rfl|rfl
    · exact ⟨i+1,j,by rw [run_succ,List.cons_append,he]⟩
    · cases i with
      | zero => exact ⟨0,j+1,by simp [he,run_succ]⟩
      | succ i =>
        exfalso
        apply hn [] (run x i ++ run z j)
        simp only [he,run_succ,List.cons_append,List.nil_append]

end Hughes.Gap
