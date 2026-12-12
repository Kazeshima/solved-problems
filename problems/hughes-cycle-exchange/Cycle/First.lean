import Cycle.Only

/-!
# Trying the first triple beginning at a free turn
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

variable {α : Type} {g : Streams α}

theorem Only.first_support (ho : Only n (free g h) h x z)
    (ht : Triple n h x i j) (_hj : j < z) (a : Nat) (ha : a ≤ n)
    (he : free g (swap h x i j) a) (hb : step (swap h x i j) a = true) :
    a = middle x i j ∨ a = z := by
  by_cases hh : a < x ∨ j < a
  · have hc := ho.all a ha ((ht.remote g a ha hh).mpr he) ((ht.outside_step hh).symm.trans hb)
    have := ht.left.lt
    have := ht.right.lt
    omega
  exact Or.inl (ht.sole (by omega) (by omega) hb)

theorem Only.first_live (ho : Only n (free g h) h x z)
    (ht : Triple n h x i j) (hj : j < z)
    (hf : ¬ free g (swap h x i j) (middle x i j)) :
    Least n (free g (swap h x i j)) (swap h x i j) := by
  apply sparse_least _ _ _ z
  intro a ha he hb
  rcases ho.first_support ht hj a ha he hb with heq | heq
  · subst a; contradiction
  exact heq

theorem Only.first_end (ho : Only n (free g h) h x z)
    (ht : Triple n h x i j) (hs : Span h j z) :
    Least n (free g (swap h x i j)) (swap h x i j) := by
  by_cases hf : free g (swap h x i j) (middle x i j)
  · have hex : Only n (free g (swap h x i j)) (swap h x i j) (middle x i j) z :=
      ⟨Nat.lt_trans ht.mid.2 hs.lt, ho.le, hf, (ht.remote g z ho.le (Or.inr hs.lt)).mp ho.ez,
        ht.swapped_inner, (ht.outside_step (Or.inr hs.lt)).trans ho.bz,ho.first_support ht hs.lt⟩
    apply hex.flat (e:= !h x)
    intro a ha hz
    by_cases hj : a ≤ j
    · exact ht.swapped_last a ha hj
    rw [swap_out h x i j _ (Or.inr (by omega)),hs.flat a (by omega) hz,ht.right.value,
      ht.left.value]
    simp
  exact ho.first_live ht hs.lt hf

theorem Only.next_live (ho : Only n (free g h) h x z) (hl : Least n (free g h) h)
    (ht : Triple n h i j k) (hx : x < i) (hz : k < z)
    (hf : ¬ free g (swap h i j k) (middle i j k)) :
    Least n (free g (swap h i j k)) (swap h i j k) := by
  have hn := ho.le
  have := ho.lt
  have hs : Only n (free g (swap h i j k)) (swap h i j k) x z := by
    refine ⟨ho.lt,ho.le,(ht.remote g x (by omega) (Or.inl hx)).mp ho.ex,
      (ht.remote g z hn (Or.inr hz)).mp ho.ez,(ht.outside_step (Or.inl hx)).trans ho.bx,
      (ht.outside_step (Or.inr hz)).trans ho.bz,?_⟩
    intro a ha he hb
    by_cases hh : a < i ∨ k < a
    · exact ho.all a ha ((ht.remote g a ha hh).mpr he) ((ht.outside_step hh).symm.trans hb)
    have heq := ht.sole (by omega) (by omega) hb
    subst a; contradiction
  apply hs.minimum
  have hh : Balanced n (swap h i j k) h := Eq.symm ht.balanced
  have hv := swap_out h i j k
  unfold gain
  rw [hv.after hh (Nat.le_of_lt hz) hn,hv.after hh (Nat.le_of_lt hz) hn,
    hv.at_cut (Nat.le_of_lt hx),hv.at_cut (Nat.le_of_lt hx)]
  exact ho.necessary hl

end Hughes.Cycle
