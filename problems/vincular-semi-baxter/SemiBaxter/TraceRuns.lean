import SemiBaxter.TraceOrder

/-! Maximal ascending runs are the normal words for separated intervals. -/

noncomputable section
namespace SemiBaxter.Trace
open Classical

abbrev Blocks := List Word

def separate (a b : Word) : Prop :=
  a ≠ [] ∧ b ≠ [] ∧ ∀ x ∈ a, ∀ y ∈ b, x < y

def Good (a : Word) : Prop := a ≠ [] ∧ a.Pairwise (· < ·)
def Valid (w : Blocks) : Prop := ∀ a ∈ w, Good a

theorem has_letter {a : Word} (h : a ≠ []) : ∃ x, x ∈ a := by
  cases a with
  | nil => contradiction
  | cons x a => exact ⟨x,.head _⟩

theorem sep_strict : Strict separate where
  asymm := by
    intro a b h g
    obtain ⟨x,hx⟩ := has_letter h.1
    obtain ⟨y,hy⟩ := has_letter h.2.1
    exact Nat.lt_asymm (h.2.2 x hx y hy) (g.2.2 y hy x hx)
  trans := by
    intro a b c h g
    obtain ⟨y,hy⟩ := has_letter h.2.1
    exact ⟨h.1,g.2.1,fun x hx z hz =>
      lt_trans (h.2.2 x hx y hy) (g.2.2 y hy z hz)⟩

def addLetter (x : ℕ) : Blocks → Blocks
  | [] => [[x]]
  | a :: w => if separate [x] a then (x :: a) :: w else [x] :: a :: w

def runs : Word → Blocks
  | [] => []
  | x :: w => addLetter x (runs w)

variable {a b : Word} {w : Blocks} {x : ℕ}

@[simp] theorem valid_cons : Valid (a :: w) ↔ Good a ∧ Valid w := by simp [Valid]

theorem flatten_runs (v : Word) : (runs v).flatten = v := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    rw [runs]
    generalize runs v = s at ih ⊢
    cases s with
    | nil => simp [addLetter,← ih]
    | cons a w =>
      rw [addLetter]
      split <;> simp [← ih]

theorem runs_valid (v : Word) : Valid (runs v) := by
  induction v with
  | nil => simp [runs,Valid]
  | cons y v ih =>
    rw [runs]
    generalize runs v = s at ih ⊢
    cases s with
    | nil => simp [addLetter, Valid, Good]
    | cons a w =>
      rw [addLetter]
      split
      next h =>
        rw [valid_cons] at ih ⊢
        exact ⟨⟨by simp,List.pairwise_cons.mpr
          ⟨h.2.2 y (.head _),ih.1.2⟩⟩,ih.2⟩
      next => exact valid_cons.mpr ⟨by simp [Good],ih⟩

theorem runs_normal (v : Word) : Normal separate (runs v) := by
  induction v with
  | nil => trivial
  | cons y v ih =>
    rw [runs]
    generalize runs v = s at ih ⊢
    cases s with
    | nil => simp [addLetter, Normal]
    | cons a w =>
      rw [Normal] at ih
      rw [addLetter]
      split
      next h =>
        refine ⟨?_,ih.2⟩
        intro b t he g
        exact ih.1 b t he ⟨h.2.1,g.2.1,fun i hi => g.2.2 i (.tail _ hi)⟩
      next h => exact ⟨clear_cons.mpr h,ih⟩

theorem recover_block (ga : Good a) (hc : Clear separate a w) (v : Word) (hv : runs v = w) :
    runs (a ++ v) = a :: w := by
  induction a with
  | nil => exact False.elim (ga.1 rfl)
  | cons x a ih =>
    cases a with
    | nil =>
      rw [List.singleton_append, runs,hv]
      cases w with
      | nil => rfl
      | cons b w => rw [addLetter, if_neg (clear_cons.mp hc)]
    | cons y a =>
      obtain ⟨hx,hp⟩ := List.pairwise_cons.mp ga.2
      have hh : Clear separate (y :: a) w := by
        intro b t he g
        apply hc b t he
        refine ⟨ga.1,g.2.1,?_⟩
        intro i hi j hj
        rcases List.mem_cons.mp hi with rfl | hm
        · exact lt_trans (hx y (.head _)) (g.2.2 y (.head _) j hj)
        · exact g.2.2 i hm j hj
      have hs : separate [x] (y :: a) := by simpa [separate] using hx
      rw [List.cons_append,runs,ih ⟨by simp,hp⟩ hh,addLetter,if_pos hs]

theorem recover (hg : Valid w) (hn : Normal separate w) : runs w.flatten = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [valid_cons] at hg
    rw [Normal] at hn
    rw [List.flatten_cons]
    exact recover_block hg.1 hn.1 _ (ih hg.2 hn.2)

end SemiBaxter.Trace
