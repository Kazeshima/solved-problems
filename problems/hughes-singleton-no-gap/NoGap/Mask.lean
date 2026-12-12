import NoGap.Classification

/-!
# Labelled shuffles

A mask here retains each output letter along with its source.
The tag true means inserted, and false means base. A positive
number of slots bounds the number of true runs and conversely.
-/

namespace Hughes.Gap
variable {α : Type}

abbrev Mask (α : Type) := List (Bool × α)

def ink (b : Bool) (w : List α) : Mask α := w.map (fun x => (b,x))
def showWord (m : Mask α) : List α := m.map Prod.snd
def readSide (b : Bool) : Mask α → List α
  | [] => []
  | (c,x)::m => if c=b then x::readSide b m else readSide b m

abbrev ins : Mask α → List α := readSide true
abbrev base : Mask α → List α := readSide false

structure Same (m n : Mask α) : Prop where
  word : showWord m = showWord n
  left : ins m = ins n
  right : base m = base n

variable {m n : Mask α} {x y : α} {u v w : List α} {k : Nat}

theorem Same.symm (h : Same m n) : Same n m :=
  ⟨h.word.symm,h.left.symm,h.right.symm⟩

@[simp] theorem word_nil : showWord ([] : Mask α) = [] := rfl
@[simp] theorem word_cons (a : Bool × α) (m : Mask α) :
    showWord (a::m) = a.2 :: showWord m := rfl
@[simp] theorem word_append (m n : Mask α) :
    showWord (m++n) = showWord m ++ showWord n := List.map_append
@[simp] theorem word_len (m : Mask α) : (showWord m).length = m.length :=
  List.length_map _
@[simp] theorem word_reverse (m : Mask α) :
    showWord m.reverse = (showWord m).reverse := List.map_reverse
@[simp] theorem read_nil (b : Bool) : readSide b ([] : Mask α) = [] := rfl
@[simp] theorem read_cons (b c : Bool) (x : α) (m : Mask α) :
    readSide b ((c,x)::m) = if c=b then x::readSide b m else readSide b m := rfl
@[simp] theorem read_append (b : Bool) (m n : Mask α) :
    readSide b (m++n) = readSide b m ++ readSide b n := by
  induction m with
  | nil => simp
  | cons a m ih =>
    obtain ⟨c,x⟩ := a
    by_cases h : c=b <;> simp [h,ih]
@[simp] theorem read_reverse (b : Bool) (m : Mask α) :
    readSide b m.reverse = (readSide b m).reverse := by
  induction m with
  | nil => simp
  | cons a m ih =>
    obtain ⟨c,x⟩ := a
    by_cases h : c=b <;> simp [h,ih]

@[simp] theorem ink_nil (b : Bool) : ink b ([] : List α) = [] := rfl
@[simp] theorem ink_cons (b : Bool) (x : α) (w : List α) :
    ink b (x::w) = (b,x)::ink b w := rfl
@[simp] theorem word_ink (b : Bool) (w : List α) : showWord (ink b w) = w := by
  induction w <;> simp [*]
@[simp] theorem read_ink (b c : Bool) (w : List α) :
    readSide b (ink c w) = if c=b then w else [] := by
  by_cases h : c=b <;> induction w <;> simp_all

theorem Same.reverse (h : Same m n) : Same m.reverse n.reverse := by
  obtain ⟨hw,hl,hr⟩ := h
  constructor <;> simp_all [ins,base]

theorem mask_weave (m : Mask α) : Weave (ins m) (base m) (showWord m) := by
  induction m with
  | nil => exact Weave.empty
  | cons a m ih =>
    obtain ⟨b,x⟩ := a
    cases b
    · exact ih.right x
    · exact ih.left x

theorem mask_size (m : Mask α) : m.length = (ins m).length + (base m).length := by
  simpa using (mask_weave m).length

def toll (b c : Bool) : Nat := if b = false ∧ c = true then 1 else 0
def starts (b : Bool) : Mask α → Nat
  | [] => 0
  | (c,_)::m => toll b c + starts c m

theorem starts_deletion (b : Bool) (l r : Mask α) (a : Bool × α) :
    starts b (l++r) ≤ starts b (l++a::r) := by
  induction l generalizing b with
  | nil =>
    obtain ⟨c,x⟩ := a
    cases r with
    | nil => simp [starts]
    | cons h r =>
      obtain ⟨d,y⟩ := h
      cases b <;> cases c <;> cases d <;> simp [starts,toll] <;> omega
  | cons h l ih =>
    obtain ⟨c,x⟩ := h
    exact Nat.add_le_add_left (ih c) (toll b c)

theorem starts_pair (b c : Bool) (l r : Mask α) (x y : α) :
    starts b (l++(!c,y)::(c,x)::r) ≤ starts b (l++r) + 1 := by
  induction l generalizing b with
  | nil =>
    cases r with
    | nil => cases b <;> cases c <;> simp [starts,toll]
    | cons h r =>
      obtain ⟨d,z⟩ := h
      cases b <;> cases c <;> cases d <;> simp [starts,toll] <;> omega
  | cons h l ih =>
    obtain ⟨c,z⟩ := h
    simp only [List.cons_append,starts]
    have := ih c
    omega

end Hughes.Gap
