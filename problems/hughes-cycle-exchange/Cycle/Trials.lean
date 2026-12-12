import Cycle.First

/-!
# Trying the next triple

If the first new turn is free, the length of the second run is a period
of its own source. The next exchange therefore puts its new turn at the
same free or nonfree status as the last old turn in that triple.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

variable {α : Type} {g : Streams α}

theorem Coherent.period (hg : Coherent g) (hf : Flat p x y a) (hx : x ≤ y)
    (ex : free g p x) (ey : free g p y) :
    ∀ i, g a (i+(y-x)) = g a i := by
  have hp := hf.mass_eq hx
  have hh := hf.no_mass hx
  rw [free_iff _ _ _ a] at ex ey
  unfold headAt at ex ey
  rw [hh,←ex] at ey
  intro i
  have ht := (hg.shift _ _ _ _ i).mpr ey
  apply (hg.shift a a _ _ (mass p a x)).mp
  rw [show i+(y-x)+mass p a x = mass p a y + i by omega,Nat.add_comm i (mass p a x)]
  exact ht

theorem Triple.next_status (ht : Triple n h i j k)
    (hp : ∀ s, g (!h i) (s+(j-i)) = g (!h i) s) :
    free g h k ↔ free g (swap h i j k) (middle i j k) := by
  have hf := ht.left.flat
  have hs := ht.second
  have ha := ht.swapped_first
  have hx := ht.left.lt
  have hy := ht.right.lt
  have hm := ht.mid.1
  have hm₁ := hf.mass_eq (Nat.le_of_lt hx)
  have hm₂ := hf.no_mass (Nat.le_of_lt hx)
  rw [Bool.not_not] at hm₂
  have hm₃ := hs.mass_eq (Nat.le_of_lt hy)
  have hm₄ := hs.no_mass (Nat.le_of_lt hy)
  have hm₅ := ha.mass_eq (Nat.le_of_lt hm)
  have hm₆ := ha.no_mass (Nat.le_of_lt hm)
  have ho := swap_out h i j k
  rw [ho.at_cut (Nat.le_refl i)] at hm₅ hm₆
  have ht' : mass h (h i) k = mass (swap h i j k) (h i) (middle i j k) := by
    unfold middle at *
    omega
  have he : mass h (!h i) k = mass (swap h i j k) (!h i) (middle i j k) + (j-i) := by omega
  rw [free_iff g h k (h i),free_iff g _ _ (h i)]
  unfold headAt
  rw [ht',he,hp]

theorem Triple.two_trials (ht : Triple n h x i j) (hs : Span h j k)
    (hg : Coherent g) (ex : free g h x)
    (et : free g (swap h x i j) (middle x i j)) (hk : k ≤ n) :
    free g h k ↔ free g (swap h i j k) (middle i j k) := by
  have he : free g (swap h x i j) x := by
    unfold free headAt
    rw [(swap_out h x i j).at_cut (Nat.le_refl x),(swap_out h x i j).at_cut (Nat.le_refl x)]
    exact ex
  have hh := hg.period ht.swapped_first (Nat.le_of_lt ht.mid.1) he et
  have ht' : Triple n h i j k := ⟨ht.right,hs,hk⟩
  apply ht'.next_status
  rw [ht.left.value,Bool.not_not]
  have := ht.right.lt
  rw [show middle x i j - x = j-i by unfold middle; omega] at hh
  exact hh

end Hughes.Cycle
