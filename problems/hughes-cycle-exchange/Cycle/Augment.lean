import Cycle.Cap

/-!
# An augmenting interval

We sum the one-interval inequality over the maximal intervals of disagreement
of two paths. This argument only uses the freedom of the endpoint cuts.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

structure Opposite (h p : Path) (x y : Nat) : Prop where
  lt : x < y
  first : h x = p x
  last : h (y+1) = p (y+1)
  mid : ∀ i, x < i → i ≤ y → h i = !p i

theorem Opposite.left (ho : Opposite h p x y) : step h x = !step p x := by
  unfold step
  rw [ho.first, ho.mid _ (by omega : x < x+1) ho.lt]
  cases p x <;> cases p (x+1) <;> decide

theorem Opposite.right (ho : Opposite h p x y) : step h y = !step p y := by
  unfold step
  rw [ho.last, ho.mid y ho.lt (Nat.le_refl _)]
  cases p y <;> cases p (y+1) <;> decide

theorem Opposite.window (ho : Opposite h p x y) (hf : Fits n E h p) (hy : y ≤ n) :
    Window n E x y := by
  have := ho.lt
  refine ⟨ho.lt,hy,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have hu := hf.fixed x (by omega) hn
    rw [ho.left] at hu
    cases step p x <;> simp_all
  · apply Classical.byContradiction
    intro hn
    have hu := hf.fixed y hy hn
    rw [ho.right] at hu
    cases step p y <;> simp_all

theorem Opposite.delta_cost (ho : Opposite h p x y) :
    (cost h (y+1) : Int) - cost p (y+1) = ((cost h x : Int) - cost p x) +
      (2 - 2 * (bit (step p x) : Int) - 2 * bit (step p y)) := by
  have hv := cost_splice (h:=h) (p:=p) (show x+1 ≤ y from ho.lt) (by
    intro t ht hj
    unfold step
    rw [ho.mid t ht (by omega), ho.mid _ (by omega : x < t+1) hj]
    exact flip_step _ _)
  simp only [cost, ho.left, ho.right] at hv ⊢
  have := bit_not (step p x)
  have := bit_not (step p y)
  omega

theorem Opposite.delta_mass (ho : Opposite h p x y) (e : Bool) :
    diff (y+1) h p e = diff x h p e + gain p e x y := by
  have hm : mass h e y + mass p (!e) x = mass p (!e) y + mass h e x := by
    refine from_le (Nat.le_of_lt ho.lt) (Nat.add_comm _ _) ?_
    intro t ht hj ih
    rw [mass, mass, ho.mid _ (by omega : x < t+1) hj]
    have hb : ((!p (t+1)) == e) = (p (t+1) == (!e)) := by
      cases p (t+1) <;> cases e <;> decide
    rw [hb]
    omega
  unfold diff gain
  simp only [mass,ho.last]
  omega

variable {d M : Int}

theorem Cap.prefix (hc : Cap n E h p e d M) (hi : i ≤ n+1) (ha : h i = p i) :
    2 * diff i h p e ≤ M * ((cost h i : Int) - cost p i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [cost,diff,mass]
    | succ y =>
      by_cases he : h y = p y
      · have hb := ih y (by omega) (by omega) he
        have h₁ : diff (y+1) h p e = diff y h p e := by
          simp [diff,mass,ha] <;> omega
        have h₂ : (cost h (y+1) : Int) - cost p (y+1) = (cost h y : Int) - cost p y := by
          simp [cost, step_congr he ha] <;> omega
        rw [h₁,h₂]
        exact hb
      obtain ⟨x, ⟨hx,heq⟩, hmax⟩ := lastCut (P:=fun t => t ≤ y ∧ h t = p t) y
        ⟨0,Nat.zero_le _,hc.fits.ends.1⟩ (fun _ ht => ht.1)
      have hxy : x < y := by
        by_cases h : x = y
        · subst x; contradiction
        omega
      have ho : Opposite h p x y := by
        refine ⟨hxy,heq,ha,?_⟩
        intro t ht hj
        apply same_or_not
        intro he'
        have := hmax t ⟨hj,he'⟩
        omega
      have hb := ih x (by omega) (by omega) heq
      have hw := hc.scale (ho.window hc.fits (by omega))
      rw [ho.delta_cost, Int.mul_add, ho.delta_mass]
      omega

theorem Near.augment (hn : Near n E h p e d) :
    ∃ x y, Window n E x y ∧ d ≤ gain p e x y := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨M,hc⟩ := hn.cap (by
    intro x y he
    by_cases hz : d ≤ gain p e x y
    · exact False.elim (hne ⟨x,y,he,hz⟩)
    omega)
  have hp := hc.prefix (Nat.le_refl _) hc.fits.ends.2
  have he : diff (n+1) h p e = diff n h p e := by simp [diff,mass,hc.fits.ends.2] <;> omega
  rw [he, hn.value] at hp
  have hb := hc.budget
  unfold turns at hb
  have := hc.smallGain
  omega

end Hughes.Cycle
