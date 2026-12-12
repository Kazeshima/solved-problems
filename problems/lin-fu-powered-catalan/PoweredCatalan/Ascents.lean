import PoweredCatalan.Avoid

/-! First letter, least ascent top, ascent count and two minima statistics. -/

namespace PoweredCatalan

def asc : Word → ℕ
  | [] => 0
  | [_] => 0
  | u::v::s => (if u < v then 1 else 0) + asc (v::s)

def rmin : Word → ℕ
  | [] => 0
  | x::s => (if ∀ i ∈ s, x < i then 1 else 0) + rmin s

def lmin (a : Word) : ℕ := rmin a.reverse

variable {u v j k M x : ℕ} {a s l r : Word}

theorem rmin_min (hl : ∀ i ∈ l, x < i) (hr : ∀ i ∈ r, x < i) :
    rmin (l ++ x::r) = 1 + rmin r := by
  induction l with
  | nil => rw [List.nil_append,rmin,if_pos hr]
  | cons u l ih =>
    have hn : ¬ ∀ i ∈ l ++ x::r, u < i := by
      intro h
      exact not_lt_of_ge (hl _ (.head _)).le (h x (by simp))
    rw [List.cons_append,rmin,if_neg hn,zero_add]
    exact ih fun i hi => hl _ (.tail _ hi)

theorem top_lower (hM : x < M) (h : ∀ i ∈ a, x < i) : x < riseTop M a := by
  induction a with
  | nil => exact hM
  | cons u a ih =>
    have hh := ih (fun i hi => h _ (.tail _ hi))
    cases a with
    | nil => exact hM
    | cons v a =>
      rw [riseTop]
      split
      · exact lt_min (h _ (.tail _ (.head _))) hh
      · exact hh

theorem top_le (M : ℕ) (s : Word) : riseTop M s ≤ M := by
  induction s with
  | nil => exact le_rfl
  | cons u s ih =>
    cases s with
    | nil => exact le_rfl
    | cons v s => rw [riseTop]; split <;> omega

namespace Separate

theorem rev (h : Separate x M l r) : Separate x M r.reverse l.reverse :=
  ⟨h.mid,fun i hi => h.right i (List.mem_reverse.mp hi),
    fun i hi => h.left i (List.mem_reverse.mp hi),
    List.disjoint_left.mpr fun _ hi hj =>
      List.disjoint_left.mp h.apart (List.mem_reverse.mp hj) (List.mem_reverse.mp hi)⟩

theorem lcount (h : Separate x M l r) : lmin (l ++ x::r) = 1 + lmin l := by
  simp only [lmin,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  exact rmin_min (fun i hi => (h.rev.left i hi).1) (fun i hi => (h.rev.right i hi).1)

theorem rcount (h : Separate x M l r) : rmin (l ++ x::r) = 1 + rmin r :=
  rmin_min (fun i hi => (h.left i hi).1) (fun i hi => (h.right i hi).1)

theorem first (h : Separate x M l r) :
    (l ++ x::r).headD 0 = max x (l.headD 0) := by
  cases l with
  | nil => simp
  | cons u l => exact (max_eq_right (h.left u (.head _)).1.le).symm

theorem ascent_count (h : Separate x M l r) :
    asc (l ++ x::r) = asc l + (asc r + nonempty r) := by
  have he : asc (x::r) = asc r + nonempty r := by
    cases r with
    | nil => rfl
    | cons y r => rw [asc,if_pos (h.right y (.head _)).1,Nat.add_comm]; rfl
  rw [← he]
  induction l with
  | nil => simp [asc]
  | cons u l ih =>
    have hu := (h.left u (.head _)).1
    have hh := ih h.tail
    cases l with
    | nil => simp [asc,not_lt_of_ge hu.le]
    | cons v l =>
      simp only [List.cons_append] at hh ⊢
      rw [asc,hh]
      conv_rhs => rw [asc,Nat.add_assoc]

theorem top_all (h : Separate x M l r) :
    riseTop M (l ++ x::r) = min (riseTop M l) (riseTop M (x::r)) := by
  induction l with
  | nil =>
    exact (min_eq_right (top_le M (x::r))).symm
  | cons u l ih =>
    have hu := (h.left u (.head _)).1
    have hh := ih h.tail
    cases l with
    | nil =>
      rw [List.singleton_append,riseTop,riseTop,if_neg (not_lt_of_ge hu.le)]
      exact hh
    | cons v l =>
      simp only [List.cons_append] at hh ⊢
      rw [riseTop,hh]
      conv_rhs => rw [riseTop]
      split <;> omega

theorem top (h : Separate x M l r) (ht : high r < riseTop M l) :
    riseTop M (l ++ x::r) =
      if r = [] then riseTop M l else min (r.headD 0) (riseTop M r) := by
  rw [h.top_all]
  cases r with
  | nil =>
    exact min_eq_left (top_le _ _)
  | cons y r =>
    rw [riseTop,if_pos (h.right y (.head _)).1,if_neg (by simp)]
    have hy : y ≤ high (y::r) := le_high (.head _)
    exact min_eq_right (by omega)

end Separate
end PoweredCatalan
