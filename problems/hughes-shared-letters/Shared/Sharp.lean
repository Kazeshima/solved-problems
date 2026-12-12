import Shared.Ideals

/-!
A sharp jump and an inexact individual block exchange.
A finite mask enumeration certifies the two nontrivial degrees.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def masks : Nat → List α → List α → List (Mask α)
  | 0, _, _ => [[]]
  | k+1, u, v =>
    (match u with
     | [] => []
     | x::s => (masks k s v).map (List.cons (true,x))) ++
    (match v with
     | [] => []
     | y::s => (masks k u s).map (List.cons (false,y)))

theorem in_masks (m : Mask α) : m ∈ masks m.length (ins m) (base m) := by
  induction m with
  | nil => simp [ins,base,masks]
  | cons z m ih =>
    obtain ⟨b,x⟩ := z
    cases b
    · simp only [List.length_cons,masks,ins,base,read_cons] at *
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · simp only [List.length_cons,masks,ins,base,read_cons] at *
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem minimum_certificate
    (h : ∀ n ∈ masks m.length (ins m) (base m), showWord n = showWord m →
      starts false m ≤ starts false n) :
    degree m = max 1 (starts false m) := by
  apply degree_eq (same_refl _)
  intro n hn
  have hh := h n (by rw [hn.left,hn.right,same_size hn]; exact in_masks _) hn.word.symm
  rw [walk_cost,walk_cost]
  omega

namespace Example

def top : Mask Nat :=
  [(true,0),(false,1),(false,2),(true,1),(false,3),(true,2)]
def small : Mask Nat :=
  [(true,0),(false,1),(false,2),(true,1),(true,2),(false,3)]
def middle : Mask Nat :=
  [(true,0),(true,1),(false,1),(false,2),(false,3),(true,2)]

theorem sharp :
    Neat top ∧ ShiftLeft top small ∧ ShiftLeft top middle ∧
    degree top = 3 ∧ degree small = 1 ∧ degree middle = 2 := by
  refine ⟨(Clean.from_nodup (u:=ins top) (v:=base top) (by decide) (by decide)).protected,
    ?_,?_,?_,?_,?_⟩
  · exact ⟨[],[(true,1),(false,2),(false,1),(true,0)],[2],[3],
      by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨[(true,2),(false,3)],[(true,0)],[1],[2,1],
      by decide,by decide,by decide,by decide,by decide,by decide⟩
  · rw [minimum_certificate (m:=top) (by decide)]; decide
  · have hh : Insert 1 (ins small) (base small) (showWord small) :=
      one [] [1,2,3] [0,1,2]
    exact degree_unique ⟨by decide,hh,fun _ hj _ => hj⟩
  · rw [minimum_certificate (m:=middle) (by decide)]; decide

theorem sharp_adjacent :
    ∃ (l r : Mask Nat) (x y : Nat),
      top = l++(false,y)::(true,x)::r ∧ small = l++(true,x)::(false,y)::r ∧
      top.length = 6 ∧ degree top = degree small + 2 :=
  ⟨[(true,0),(false,1),(false,2),(true,1)],[],2,3,rfl,rfl,rfl,
    by rw [sharp.2.2.2.1,sharp.2.2.2.2.1]⟩

end Example

end Hughes.Gap.Shared
