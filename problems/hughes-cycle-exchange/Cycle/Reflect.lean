import Cycle.Period

/-!
# Reflecting a segment between free cuts

Reversing the tags on the segment leaves all exterior turns unchanged
except possibly the two end cuts.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

def reflect (h : Path) (x z : Nat) : Path :=
  fun i => if x < i ∧ i ≤ z then h (x+z+1-i) else h i

theorem reflect_out (h : Path) (x z : Nat) : Outside (reflect h x z) h x z :=
  fun _ ho => if_neg (by omega)

theorem reflect_in (h : Path) (hx : x < i) (hz : i ≤ z) :
    reflect h x z i = h (x+z+1-i) := if_pos ⟨hx,hz⟩

theorem reflect_step (h : Path) (hx : x < i) (hz : i < z) :
    step (reflect h x z) i = step h (x+z-i) := by
  unfold step
  rw [reflect_in h hx (by omega),reflect_in h (by omega : x < i+1) hz,
    show x+z+1-i = x+z-i+1 by omega,show x+z+1-(i+1) = x+z-i by omega]
  cases h (x+z-i) <;> cases h (x+z-i+1) <;> rfl

theorem reflect_mass (h : Path) (b : Bool) (hx : x ≤ i) (hz : i ≤ z) :
    mass (reflect h x z) b i + mass h b (x+z-i) = mass h b x + mass h b z := by
  refine from_le (P:=fun t => mass (reflect h x z) b t + mass h b (x+z-t)
    = mass h b x + mass h b z) hx ?_ ?_
  · dsimp only
    rw [(reflect_out h x z).at_cut (Nat.le_refl _) b,show x+z-x = z by omega]
  intro t xt ti ih
  rw [mass,reflect_in h (by omega : x < t+1) (by omega),
    show x+z+1-(t+1) = x+z-t by omega]
  conv at ih =>
    lhs; rhs
    rw [show x+z-t = x+z-(t+1)+1 by omega,mass,
      show x+z-(t+1)+1 = x+z-t by omega]
  omega

theorem reflect_balance (h : Path) (hx : x ≤ z) (hz : z ≤ n) :
    Balanced n h (reflect h x z) := by
  have hm := reflect_mass h true hx (Nat.le_refl _)
  rw [show x+z-z = x by omega] at hm
  have hh := (reflect_out h x z).mass_total hz true
  have := (reflect_out h x z).at_cut (Nat.le_refl x) true
  unfold Balanced
  omega

theorem reflect_cost (h : Path) (hx : x < i) (hz : i ≤ z) :
    cost (reflect h x z) i + cost h (x+z+1-i) =
      cost (reflect h x z) (x+1) + cost h z := by
  refine from_le (P:=fun t => cost (reflect h x z) t + cost h (x+z+1-t)
    = cost (reflect h x z) (x+1) + cost h z) hx ?_ ?_
  · dsimp only [Nat.succ_eq_add_one]
    rw [show x+z+1-(x+1) = z by omega]
  intro t xt ti ih
  rw [cost,reflect_step h xt (by omega : t < z),
    show x+z+1-(t+1) = x+z-t by omega]
  rw [show x+z+1-t = x+z-t+1 by omega,cost] at ih
  omega

theorem reflect_budget (h : Path) (hx : x < z) (hz : z ≤ n) :
    turns n (reflect h x z) ≤ turns n h + 2 := by
  have hm := reflect_cost h hx (Nat.le_refl _)
  rw [show x+z+1-z = x+1 by omega] at hm
  have hh := (reflect_out h x z).turns_total hz
  simp only [cost] at hm hh
  have := bit_le (step (reflect h x z) x)
  have := bit_le (step (reflect h x z) z)
  omega

theorem Triple.reflected (ht : Triple n h x y z) : reflect h x z = swap h x y z := by
  funext i
  have := ht.left.lt
  have := ht.right.lt
  by_cases ho : i ≤ x ∨ z < i
  · rw [reflect_out h x z i ho,swap_out h x y z i ho]
  rw [reflect_in h (by omega : x < i) (by omega : i ≤ z)]
  by_cases hi : i ≤ middle x y z
  · rw [ht.swapped_first _ (by omega) hi]
    unfold middle at hi
    exact ht.second _ (by omega) (by omega)
  rw [ht.swapped_last _ (by omega : middle x y z < i) (by omega : i ≤ z)]
  unfold middle at hi
  exact ht.left.flat _ (by omega) (by omega)

end Hughes.Cycle
