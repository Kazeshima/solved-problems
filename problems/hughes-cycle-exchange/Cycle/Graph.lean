import Cycle.Degree

/-!
# Finite tests for the stream hypothesis

The union of the two adjacency relations need only be a partial injection.
We complete it by transpositions of values on the original alphabet.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

def edges : List α → List (α × α)
  | [] => []
  | [_] => []
  | x::y::w => (x,y)::edges (y::w)

def PartialBijection (s : List (α × α)) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, c.1 = d.1 ↔ c.2 = d.2

def Reversible (u v : List α) := PartialBijection (edges u ++ edges v)

def swapValues (a b : α) [DecidableEq α] (x : α) :=
  if x = a then b else if x = b then a else x

theorem swap_twice (a b x : α) [DecidableEq α] :
    swapValues a b (swapValues a b x) = x := by
  by_cases ha : x = a
  · subst x; by_cases h : a = b <;> simp_all [swapValues]
  by_cases hb : x = b
  · subst x; simp [swapValues,ha]
  simp [swapValues,ha,hb]

theorem PartialBijection.extend {s : List (α × α)} (hp : PartialBijection s) :
    ∃ f : α → α, (∀ a b, f a = f b → a = b) ∧ ∀ c ∈ s, f c.1 = c.2 := by
  classical
  induction s with
  | nil => exact ⟨id,fun _ _ h => h,by simp⟩
  | cons c s ih =>
    have hh := ih (fun d hd t ht => hp d (by simp [hd]) t (by simp [ht]))
    obtain ⟨f,hf,hs⟩ := hh
    let sw := swapValues (f c.1) c.2
    refine ⟨fun x => sw (f x),?_,?_⟩
    · intro a b hab
      have hh := congrArg sw hab
      simp only [sw,swap_twice] at hh
      exact hf _ _ hh
    intro d hd
    rcases List.mem_cons.mp hd with h | h
    · subst d; simp [sw,swapValues]
    have he := hp d hd c List.mem_cons_self
    by_cases h₁ : d.1 = c.1
    · simp [sw,swapValues,h₁,he.mp h₁]
    have h₂ : f d.1 ≠ f c.1 := fun hv => h₁ (hf _ _ hv)
    have h₃ : f d.1 ≠ c.2 := fun hv => h₁ (he.mpr ((hs d h).symm.trans hv))
    change swapValues (f c.1) c.2 (f d.1) = d.2
    rw [swapValues, if_neg h₂, if_neg h₃]
    exact hs d h

def orbit (f : α → α) (x : α) : Nat → α
  | 0 => x
  | i+1 => f (orbit f x i)

theorem orbit_add (f : α → α) (a : α) (i : Nat) :
    initial (orbit f a) (i+1) = a :: initial (orbit f (f a)) i := by
  have shift : ∀ i, orbit f (f a) i = orbit f a (i+1) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg f ih
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [initial,ih,initial,← shift]
    rfl

theorem orbit_initial (f : α → α) (a : α) (s : List α)
    (he : ∀ c ∈ edges (a::s), f c.1 = c.2) :
    a::s = initial (orbit f a) (a::s).length := by
  induction s generalizing a with
  | nil => rfl
  | cons b s ih =>
    have e₁ : f a = b := he (a,b) (by simp [edges])
    have e₂ := ih b (fun c h => he c (by simp [edges,h]))
    rw [List.length_cons,orbit_add,e₁]
    exact congrArg (List.cons a) e₂

theorem Reversible.streams {a b : α} (hu : Reversible (a::u) (b::v)) :
    ∃ g : Streams α, Coherent g ∧ From g (a::u) (b::v) := by
  obtain ⟨f,hf,ht⟩ := PartialBijection.extend hu
  refine ⟨fun t => orbit f (if t then a else b),?_,?_,?_⟩
  · intro c d i j
    simp only [orbit]
    exact ⟨hf _ _,congrArg f⟩
  · exact orbit_initial _ _ _ (fun c h => ht c (List.mem_append_left _ h))
  · exact orbit_initial _ _ _ (fun c h => ht c (List.mem_append_right _ h))

end Hughes.Cycle
