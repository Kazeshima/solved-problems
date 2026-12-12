import Cycle.Encode

/-!
# Factoring the labelled output into the exchanged blocks
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

def extent (f : Nat → α) (i k : Nat) := initial (fun t => f (i+t)) k

def portion (g : Streams α) (h : Path) (i k : Nat) : Mask α :=
  initial (fun t => (h (i+t+1),emit g h (i+t))) k

theorem portion_succ (g : Streams α) (h : Path) (i k : Nat) :
    portion g h i (k+1) =
      portion g h i k ++ [(h (i+k+1),emit g h (i+k))] := rfl

theorem trail_append (g : Streams α) (h : Path) (i k : Nat) :
    trail g h (i+k) = trail g h i ++ portion g h i k := by
  induction k with
  | zero => simp [portion,initial]
  | succ k ih =>
    rw [Nat.add_succ,trail_succ,ih,portion_succ,List.append_assoc]

theorem trail_split (g : Streams α) (h : Path) (hi : i ≤ j) :
    trail g h j = trail g h i ++ portion g h i (j-i) := by
  have hh := trail_append g h i (j-i)
  rwa [Nat.add_sub_of_le hi] at hh

theorem portion_pure (g : Streams α) (hf : Flat h x y b) (hi : x + k ≤ y) :
    portion g h x k = ink b (extent (g b) (mass h b x) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [portion_succ,ih (by omega)]
    have he := (hf.restrict (Nat.le_refl x) (show x+k ≤ y by omega)).mass_eq
      (show x ≤ x+k by omega)
    have hv : mass h b (x+k) = mass h b x + k := by omega
    unfold emit headAt
    rw [hf _ (by omega : x < x+k+1) hi,hv]
    simp [extent,initial,ink]

theorem Outside.front (ho : Outside h p x y) (g : Streams α) :
    trail g h x = trail g p x := by
  refine List.ext_getElem (by simp) ?_
  intro i hi _
  rw [trail_get,trail_get]
  have hx : i < x := by simpa using hi
  unfold emit headAt
  rw [ho _ (Or.inl hx),ho.at_cut (Nat.le_of_lt hx)]

theorem Outside.tail (ho : Outside h p x y) (hb : Balanced n h p) (g : Streams α)
    (hy : y ≤ n) : portion g h y (n-y) = portion g p y (n-y) := by
  refine List.ext_getElem (by simp [portion]) ?_
  intro i hi _
  unfold portion
  rw [initial_get,initial_get]
  have hx : i < n-y := by simpa [portion] using hi
  unfold emit headAt
  rw [ho _ (Or.inr (by omega : y < y+i+1)),ho.after hb (by omega : y ≤ y+i) (by omega)]

theorem flat_chunk (g : Streams α) (h : Path) (hl : x ≤ y) (hr : y ≤ z)
    (hz : z ≤ n) (h₁ : Flat h x y b) (h₂ : Flat h y z (!b)) :
    trail g h n = trail g h x ++ ink b (extent (g b) (mass h b x) (y-x)) ++
      ink (!b) (extent (g (!b)) (mass h (!b) x) (z-y)) ++ portion g h z (n-z) := by
  rw [trail_split g h hz,trail_split g h hr,trail_split g h hl,
    portion_pure g h₁ (by omega : x+(y-x) ≤ y), portion_pure g h₂ (by omega : y+(z-y) ≤ z),
    h₁.no_mass hl]

def frontTag (r : Bool) (m : Mask α) := (label m).headD r
def backTag (l : Bool) (m : Mask α) := (label m).getLastD l

theorem trail_back (g : Streams α) (h : Path) (x : Nat) :
    backTag (h 0) (trail g h x) = h x := by
  cases x
  · rfl
  · simp [backTag, label, trail_succ]

theorem portion_front (g : Streams α) (h : Path) (hz : z ≤ n) :
    frontTag (h (n+1)) (portion g h z (n-z)) = h (z+1) := by
  by_cases hlt : z < n
  · have aux : ∀ k, 0 < k → frontTag (h (n+1)) (portion g h z k) = h (z+1) := by
      intro k hk
      have ha : 0 < (label (portion g h z k)).length := by simpa [label,portion] using hk
      have he : (label (portion g h z k)).headD (h (n+1)) =
          (label (portion g h z k))[0] := by
        generalize label (portion g h z k) = m at *
        cases m
        · contradiction
        rfl
      rw [frontTag,he]
      unfold label portion
      rw [List.getElem_map,initial_get]
    exact aux _ (by omega)
  obtain rfl : z = n := by omega
  rw [Nat.sub_self]
  rfl

end Hughes.Cycle
