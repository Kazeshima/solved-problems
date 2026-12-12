import Cycle.Ends

/-!
# Reversing the tags on an interval

The gain is measured in occurrences of the chosen tag. Its sign does not
depend on the labels outside the interval.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

def gain (h : Path) (e : Bool) (x y : Nat) : Int :=
  (mass h (!e) y : Int) - mass h (!e) x - ((mass h e y : Int) - mass h e x)

@[simp] theorem gain_self (h : Path) (e : Bool) (x : Nat) : gain h e x x = 0 := by
  unfold gain
  omega

theorem gain_add (h : Path) (e : Bool) (x y z : Nat) :
    gain h e x y + gain h e y z = gain h e x z := by unfold gain; omega

theorem gain_one (h : Path) (e : Bool) (i : Nat) :
    gain h e i (i+1) = if h (i+1) = e then -1 else 1 := by
  unfold gain
  simp only [mass]
  cases h (i+1) <;> cases e <;> simp [bit] <;> omega

theorem Flat.gain_pos (hf : Flat h x y (!e)) (hxy : x ≤ y) :
    gain h e x y = (y : Int) - x := by
  have := hf.mass_eq hxy
  have h0 := hf.no_mass hxy
  rw [Bool.not_not] at h0
  unfold gain
  omega

theorem Flat.gain_neg (hf : Flat h x y e) (hxy : x ≤ y) :
    gain h e x y = (x : Int) - y := by
  have := hf.mass_eq hxy
  have := hf.no_mass hxy
  unfold gain
  omega

def flip (h : Path) (x y : Nat) : Path :=
  fun i => if x < i ∧ i ≤ y then !h i else h i

theorem flip_in (hx : x < i) (hy : i ≤ y) : flip h x y i = !h i :=
  if_pos ⟨hx,hy⟩

theorem flip_out (h : Path) (x y : Nat) : Outside (flip h x y) h x y := by
  intro i hi
  exact if_neg (by omega)

theorem flip_step_left (h : Path) (hxy : x < y) : step (flip h x y) x = !step h x := by
  simp only [step, (flip_out h x y) x (Or.inl (by omega)), flip_in (by omega : x < x+1) hxy]
  cases h x <;> cases h (x+1) <;> decide

theorem flip_step_right (h : Path) (hxy : x < y) : step (flip h x y) y = !step h y := by
  simp only [step, (flip_out h x y) (y+1) (Or.inr (by omega)), flip_in hxy (Nat.le_refl y)]
  cases h y <;> cases h (y+1) <;> decide

theorem flip_step_other (h : Path) (hx : i ≠ x) (hy : i ≠ y) :
    step (flip h x y) i = step h i := by
  by_cases hin : x < i ∧ i < y
  · unfold step
    rw [flip_in hin.1 (by omega), flip_in (by omega : x < i+1) hin.2]
    exact flip_step _ _
  exact step_congr ((flip_out h x y) i (by omega)) ((flip_out h x y) (i+1) (by omega))

theorem Fits.flip_interval (hf : Fits n E h p) (hxy : x < y) (hy : y ≤ n)
    (ex : E x) (ey : E y) : Fits n E h (flip p x y) := by
  apply hf.trans
  refine ⟨⟨((flip_out p x y).ends hy).1.symm, ((flip_out p x y).ends hy).2.symm⟩, ?_⟩
  intro i _ ne
  exact (flip_step_other p (by rintro rfl; contradiction) (by rintro rfl; contradiction)).symm

theorem flip_cost (h : Path) (hxy : x < y) (hy : y ≤ n) :
    turns n (flip h x y) + 2 * bit (step h x) + 2 * bit (step h y) = turns n h + 2 := by
  have ht := (flip_out h x y).turns_total hy
  have hm := cost_splice (h:=flip h x y) (p:=h) (show x+1 ≤ y from hxy)
    (fun t _ _ => flip_step_other h (by omega) (by omega))
  simp only [cost] at ht
  simp only [cost, flip_step_left h hxy] at hm
  have := bit_not (step h x)
  have := bit_not (step h y)
  rw [flip_step_right h hxy] at ht
  omega

theorem flip_mass (h : Path) (e : Bool) (hxy : x ≤ y) (hy : y ≤ n) :
    (mass (flip h x y) e n : Int) = mass h e n + gain h e x y := by
  have ht := (flip_out h x y).mass_total hy e
  have hm : mass (flip h x y) e y + mass h (!e) x =
      mass h (!e) y + mass (flip h x y) e x := by
    refine from_le (P:=fun t => mass (flip h x y) e t + mass h (!e) x =
      mass h (!e) t + mass (flip h x y) e x) hxy (Nat.add_comm _ _) ?_
    intro t ht hj ih
    rw [mass, mass, flip_in (by omega : x < t+1) hj]
    have hb : ((!h (t+1)) == e) = (h (t+1) == (!e)) := by
      cases h (t+1) <;> cases e <;> decide
    rw [hb]
    omega
  unfold gain
  omega

theorem gain_unchanged (h : Path) (e : Bool) (hij : i ≤ j) (hd : j ≤ x ∨ y ≤ i) :
    gain (flip h x y) e i j = gain h e i j := by
  have aux (b : Bool) := mass_splice (h:=flip h x y) (p:=h) hij
    (fun t _ _ => flip_out h x y t (by omega)) b
  have := aux e
  have := aux (!e)
  unfold gain
  omega

end Hughes.Cycle
