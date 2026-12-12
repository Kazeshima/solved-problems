import Cycle.Ends

/-!
# Consecutive turns and whole-block exchanges

Replacing two runs by two constant strings allows empty pieces. For the actual
exchange both lengths stay positive and are interchanged.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

structure Span (h : Path) (x y : Nat) : Prop where
  lt : x < y
  first : step h x = true
  last : step h y = true
  off : ∀ i, x < i → i < y → step h i = false

structure Triple (n : Nat) (h : Path) (x y z : Nat) : Prop where
  left : Span h x y
  right : Span h y z
  le : z ≤ n

theorem Span.flat (h₁ : Span h x y) : Flat h x y (!h x) := by
  have he := flat_of_no_step h h₁.lt h₁.off
  rwa [same_or_not (Ne.symm (step_on.mp h₁.first))] at he

theorem Span.value (h₁ : Span h x y) : h y = !h x := h₁.flat y h₁.lt (Nat.le_refl _)

theorem Span.count (h₁ : Span h x y) : cost h y = cost h x + 1 := by
  rw [h₁.flat.cost_eq h₁.lt,cost,h₁.first,bit_true]

theorem Triple.second (ht : Triple n h x y z) : Flat h y z (h x) := by
  have := ht.right.flat
  rwa [ht.left.value,Bool.not_not] at this

theorem Triple.after (ht : Triple n h x y z) : h (z+1) = !h x := by
  rw [same_or_not (Ne.symm (step_on.mp ht.right.last)),ht.right.value,
    ht.left.value]
  simp

theorem Triple.count (ht : Triple n h x y z) : cost h (z+1) = cost h x + 3 := by
  rw [cost,ht.right.count,ht.left.count,ht.right.last,bit_true]

def patch (h : Path) (x y z : Nat) (b : Bool) : Path :=
  fun i => if i ≤ x ∨ z < i then h i else if i ≤ y then b else !b

theorem patch_out (h : Path) (x y z : Nat) (b : Bool) :
    Outside (patch h x y z b) h x z := fun _ hi => if_pos hi

theorem patch_first (h : Path) (x : Nat) (hy : y ≤ z) (b : Bool) :
    Flat (patch h x y z b) x y b := by
  intro i hi hj
  rw [patch, if_neg (by omega), if_pos hj]

theorem patch_last (h : Path) (hx : x ≤ y) (z : Nat) (b : Bool) :
    Flat (patch h x y z b) y z (!b) := by
  intro i hi hj
  rw [patch, if_neg (by omega), if_neg (by omega)]

theorem patch_mass (h : Path) (hx : x ≤ y) (hy : y ≤ z) (b : Bool) :
    mass (patch h x y z b) b z + x = mass (patch h x y z b) b x + y ∧
    mass (patch h x y z b) (!b) z + y = mass (patch h x y z b) (!b) x + z :=
  (patch_first h x hy b).chunk (patch_last h hx z b) hx hy

theorem patch_cost (h : Path) (hx : x ≤ y) (hy : y ≤ z) (b : Bool) (hz : z ≤ n) :
    turns n (patch h x y z b) ≤ turns n h + 3 := by
  have hv := (patch_out h x y z b).turns_total hz
  have := (patch_first h x hy b).cost_le hx
  have := (patch_last h hx z b).cost_le hy
  have := cost_mono h (show x ≤ z+1 by omega)
  have := bit_le (step (patch h x y z b) z)
  have he : cost (patch h x y z b) (z+1) =
      cost (patch h x y z b) z + bit (step (patch h x y z b) z) := rfl
  omega

def middle (x y z : Nat) := x + (z-y)

def swap (h : Path) (x y z : Nat) := patch h x (middle x y z) z (h x)

theorem Triple.mid (ht : Triple n h x y z) :
    x < middle x y z ∧ middle x y z < z := by
  have := ht.left.lt
  have := ht.right.lt
  unfold middle
  omega

theorem swap_out (h : Path) (x y z : Nat) : Outside (swap h x y z) h x z :=
  patch_out _ _ _ _ _

theorem Triple.balanced (ht : Triple n h x y z) : Balanced n h (swap h x y z) := by
  have hx := ht.left.lt
  have hy := ht.right.lt
  have ho := (swap_out h x y z).mass_total ht.le (h x)
  have hf := (ht.left.flat.no_mass (Nat.le_of_lt hx))
  rw [Bool.not_not] at hf
  have hg := ht.second.mass_eq (Nat.le_of_lt hy)
  have hp := (patch_mass h (Nat.le_of_lt ht.mid.1) (Nat.le_of_lt ht.mid.2) (h x)).1
  unfold swap at *
  unfold middle at *
  apply balanced_of_mass (e:=h x)
  omega

theorem Triple.swapped_first (ht : Triple n h x y z) :
    Flat (swap h x y z) x (middle x y z) (h x) :=
  patch_first _ _ (Nat.le_of_lt ht.mid.2) _

theorem Triple.swapped_last (ht : Triple n h x y z) :
    Flat (swap h x y z) (middle x y z) z (!h x) :=
  patch_last _ (Nat.le_of_lt ht.mid.1) _ _

theorem Triple.swapped_left (ht : Triple n h x y z) : step (swap h x y z) x = false := by
  apply step_off.mpr
  rw [(swap_out h x y z) x (Or.inl (Nat.le_refl _))]
  exact (ht.swapped_first _ (Nat.lt_succ_self x) ht.mid.1).symm

theorem Triple.swapped_right (ht : Triple n h x y z) : step (swap h x y z) z = false := by
  apply step_off.mpr
  rw [(swap_out h x y z) (z+1) (Or.inr (Nat.lt_succ_self _)),ht.after]
  exact ht.swapped_last _ ht.mid.2 (Nat.le_refl _)

theorem Triple.swapped_inner (ht : Triple n h x y z) :
    step (swap h x y z) (middle x y z) = true := by
  apply step_on.mpr
  rw [ht.swapped_first _ ht.mid.1 (Nat.le_refl _),
    ht.swapped_last _ (Nat.lt_succ_self _) ht.mid.2]
  cases h x <;> decide

theorem Triple.swapped_turns (ht : Triple n h x y z) :
    turns n (swap h x y z) + 2 = turns n h := by
  have hv := (swap_out h x y z).turns_total ht.le
  have hp : cost (swap h x y z) (z+1) = cost (swap h x y z) x + 1 := by
    rw [cost,ht.swapped_last.cost_eq ht.mid.2,cost,ht.swapped_first.cost_eq ht.mid.1,cost,
      ht.swapped_left,ht.swapped_inner,ht.swapped_right, bit_false,bit_true]
  rw [hp,ht.count] at hv
  omega

end Hughes.Cycle
