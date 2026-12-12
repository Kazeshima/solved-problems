import Cycle.Spacing

/-!
# Selecting the exchange after augmentation

At the two ends of the interval the new path turns. If any turn is internal,
the first two strictly internal turns give two short blocks.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

variable {d : Int}

theorem Tight.ready (ht : Tight n E p e d x z) (hn : Near n E h p e d)
    (hl : Least n E h) (hs : Spaced n E h d) :
    Ready n E h p (flip p x z) e d ∧ step (flip p x z) x = true ∧
      step (flip p x z) z = true := by
  have hx := ht.lt
  have hz := ht.le
  have hf := hn.fits.flip_interval hx hz ht.left ht.right
  have hm := flip_mass p e (Nat.le_of_lt hx) hz
  have hv := hn.value
  unfold diff at hv
  rw [ht.amount] at hm
  have hb : Balanced n h (flip p x z) := balanced_of_mass (e:=e) (by omega)
  have hc := hl _ hf hb
  have ht' := flip_cost p hx hz
  have := hn.cut
  refine ⟨⟨hn,hf,hb,by omega,hs⟩,?_⟩
  rw [flip_step_left p hx,flip_step_right p hx]
  cases bx : step p x <;> cases bz : step p z <;>
    simp only [bx,bz,bit_true,bit_false] at ht' <;> first | decide | omega

theorem Tight.inner (ht : Tight n E p e d x z) (hn : Near n E h p e d)
    (hx : step (flip p x z) x = true) (hz : step (flip p x z) z = true)
    (he : ∃ t, x < t ∧ t < z ∧ step (flip p x z) t = true) :
    ∃ a b, Triple n (flip p x z) x a b ∧ (a:Int)-x < d ∧ (b:Int)-a < d := by
  let w := flip p x z
  obtain ⟨a,⟨xa,az,ha⟩,hmin⟩ := firstCut he
  have h₁ : Span w x a := by
    refine ⟨xa,hx,ha,?_⟩
    intro i hi hj
    cases hb : step w i
    · rfl
    have := hmin i ⟨hi,by omega,hb⟩
    omega
  have hn' := ht.le
  have hi : cost w a + 1 < turns n w := by
    have := cost_mono w (show a+1 ≤ z by omega)
    have h' := cost_mono w (show z+1 ≤ n+1 by omega)
    change step w a = true at ha
    change step w z = true at hz
    unfold turns
    rw [cost,ha,bit_true] at this
    rw [cost,hz,bit_true] at h'
    omega
  obtain ⟨b,hb,h₂⟩ := span_next h₁.last (by omega : a ≤ n) hi
  have ab := h₂.lt
  have bz : b < z := by
    by_cases hlt : b < z
    · exact hlt
    by_cases heq : z = b
    · subst b
      have hw : w (x+1) = w z := by
        unfold w
        rw [flip_in (Nat.lt_succ_self x) ht.lt,flip_in ht.lt (Nat.le_refl _),
          ht.first hn.pos,ht.last hn.pos]
      have hfa := h₁.flat _ (Nat.lt_succ_self _) xa
      have hfb := h₂.value
      rw [h₁.value] at hfb
      rw [hw,hfb] at hfa
      cases w x <;> simp_all
    have := h₂.off z az (by omega)
    exact False.elim (Bool.noConfusion (hz.symm.trans this))
  have hf₁ : Flat p x a (!e) := by
    rw [← ht.first hn.pos]
    apply flat_of_no_step p xa
    intro i hi hj
    rw [← flip_step_other p (by omega : i ≠ x) (by omega : i ≠ z)]
    exact h₁.off i hi hj
  have hf₂ : Flat p a b e := by
    have hop : step p a = true := by
      rw [← flip_step_other p (by omega : a ≠ x) (by omega : a ≠ z)]
      exact ha
    have heq : p (a+1) = e := by
      rw [same_or_not (Ne.symm (step_on.mp hop)), hf₁ a xa (Nat.le_refl _),
          Bool.not_not]
    rw [← heq]
    apply flat_of_no_step p ab
    intro i hi hj
    rw [← flip_step_other p (by omega : i ≠ x) (by omega : i ≠ z)]
    exact h₂.off i hi hj
  have := ht.middle a xa az
  have := ht.middle b (by omega) bz
  have := gain_add p e x a b
  have := hf₁.gain_pos (Nat.le_of_lt xa)
  have := hf₂.gain_neg (Nat.le_of_lt ab)
  exact ⟨a,b,⟨h₁,h₂,hb⟩,by omega,by omega⟩

end Hughes.Cycle
