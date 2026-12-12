import Cycle.Basic

/-!
# Interval arithmetic and extremal choices
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

theorem smallest {α : Type} {P : α → Prop} (d : α → Nat) (ex : ∃ t, P t) :
    ∃ t, P t ∧ ∀ s, P s → d t ≤ d s := by
  obtain ⟨t, ht⟩ := ex
  suffices ∀ m, ∀ t, P t → d t = m → ∃ t, P t ∧ ∀ s, P s → d t ≤ d s from
    this _ t ht rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro t ht hd
    by_cases h : ∃ s, P s ∧ d s < m
    · obtain ⟨s,hs,hle⟩ := h
      exact ih _ hle s hs rfl
    refine ⟨t, ht, fun s hs => ?_⟩
    by_cases hle : d t ≤ d s
    · exact hle
    exact False.elim (h ⟨s,hs,by omega⟩)

theorem greatest {α : Type} {P : α → Prop} (d : α → Int) (ex : ∃ t, P t)
    (bound : Int) (hb : ∀ t, P t → d t ≤ bound) :
    ∃ t, P t ∧ ∀ s, P s → d s ≤ d t := by
  obtain ⟨t,ht,hle⟩ := smallest (fun t => (bound-d t).toNat) ex
  refine ⟨t, ht, fun s hs => ?_⟩
  have := hle s hs
  have := hb t ht
  have := hb s hs
  omega

theorem firstCut {P : Nat → Prop} (ex : ∃ t, P t) :
    ∃ t, P t ∧ ∀ s, P s → t ≤ s := smallest id ex

theorem lastCut {P : Nat → Prop} (n : Nat) (ex : ∃ t, P t) (hb : ∀ t, P t → t ≤ n) :
    ∃ t, P t ∧ ∀ s, P s → s ≤ t := by
  obtain ⟨t,ht,hle⟩ := smallest (fun t => n-t) ex
  refine ⟨t, ht, fun s hs => ?_⟩
  have := hle s hs
  have := hb s hs
  have := hb t ht
  omega

def Flat (h : Path) (x y : Nat) (e : Bool) : Prop :=
  ∀ i, x < i → i ≤ y → h i = e

def Outside (h p : Path) (x y : Nat) : Prop :=
  ∀ i, i ≤ x ∨ y < i → h i = p i

theorem flat_of_no_step (h : Path) (_hxy : x < y)
    (hz : ∀ i, x < i → i < y → step h i = false) : Flat h x y (h (x+1)) := by
  intro i hi hy
  refine from_le (show x+1 ≤ i by omega) rfl ?_
  intro j hj hji ih
  exact ((step_off.mp (hz j (by omega) (by omega))).symm.trans ih)

theorem cost_eq (h : Path) (hxy : x ≤ y) (hz : ∀ i, x ≤ i → i < y → step h i = false) :
    cost h y = cost h x := by
  refine from_le hxy rfl ?_
  intro i hi hj ih
  rw [cost, hz i hi hj, bit_false, Nat.add_zero, ih]

theorem Flat.steady (hf : Flat h x y e) (hi : x < i) (hj : i < y) : step h i = false :=
  step_off.mpr ((hf i hi (by omega)).trans (hf (i+1) (by omega) hj).symm)

theorem Flat.cost_eq (hf : Flat h x y e) (hxy : x < y) :
    cost h y = cost h (x+1) :=
  Cycle.cost_eq h hxy (fun _ hi hj => hf.steady hi hj)

theorem Flat.cost_le (hf : Flat h x y e) (hxy : x ≤ y) :
    cost h y ≤ cost h x + 1 := by
  by_cases he : x = y
  · subst y; omega
  rw [hf.cost_eq (by omega), cost]
  have := bit_le (step h x)
  omega

theorem cost_mono (h : Path) (hxy : x ≤ y) : cost h x ≤ cost h y := by
  refine from_le hxy (Nat.le_refl _) ?_
  intro i _ _ ih
  rw [cost]
  omega

theorem Flat.mass_eq (hf : Flat h x y e) (hxy : x ≤ y) :
    mass h e y + x = mass h e x + y := by
  refine from_le hxy rfl ?_
  intro i hi hj ih
  rw [mass, hf (i+1) (by omega) hj, beq_self_eq_true, bit_true]
  omega

theorem Flat.no_mass (hf : Flat h x y e) (hxy : x ≤ y) :
    mass h (!e) y = mass h (!e) x := by
  have := mass_pair h e x
  have := mass_pair h e y
  have := hf.mass_eq hxy
  omega

theorem Flat.chunk (f₁ : Flat h x y e) (f₂ : Flat h y z (!e))
    (hxy : x ≤ y) (hyz : y ≤ z) :
    mass h e z + x = mass h e x + y ∧ mass h (!e) z + y = mass h (!e) x + z := by
  have := f₁.mass_eq hxy
  have := f₁.no_mass hxy
  have := f₂.mass_eq hyz
  have hb := f₂.no_mass hyz
  rw [Bool.not_not] at hb
  omega

theorem mass_splice (hij : i ≤ j) (he : ∀ t, i < t → t ≤ j → h t = p t) (b : Bool) :
    mass h b j + mass p b i = mass p b j + mass h b i := by
  refine from_le hij (Nat.add_comm _ _) ?_
  intro t ht hti ih
  rw [mass, mass, he (t+1) (by omega) hti]
  omega

theorem cost_splice (hij : i ≤ j) (he : ∀ t, i ≤ t → t < j → step h t = step p t) :
    cost h j + cost p i = cost p j + cost h i := by
  refine from_le hij (Nat.add_comm _ _) ?_
  intro t ht hti ih
  rw [cost, cost, he t ht hti]
  omega

theorem Outside.ends (ho : Outside h p x y) (hy : y ≤ n) : Ends n h p :=
  ⟨ho 0 (Or.inl (Nat.zero_le _)),ho _ (Or.inr (by omega))⟩

theorem Outside.turns_total (ho : Outside h p x y) (hy : y ≤ n) :
    turns n h + cost p (y+1) + cost h x = turns n p + cost h (y+1) + cost p x := by
  have hp := cost_splice (h:=h) (p:=p) (show 0 ≤ x by omega)
    (fun t _ ht => step_congr (ho t (Or.inl (by omega))) (ho _ (Or.inl ht)))
  have hs := cost_splice (h:=h) (p:=p) (show y+1 ≤ n+1 by omega)
    (fun t ht _ => step_congr (ho t (Or.inr ht)) (ho _ (Or.inr (by omega))))
  simp only [cost] at hp
  unfold Cycle.turns
  omega

theorem Outside.mass_total (ho : Outside h p x y) (hy : y ≤ n) (b : Bool) :
    mass h b n + mass p b y + mass h b x = mass p b n + mass h b y + mass p b x := by
  have hp := mass_splice (h:=h) (p:=p) (show 0 ≤ x by omega)
    (fun t _ ht => ho t (Or.inl ht)) b
  have hs := mass_splice (h:=h) (p:=p) hy (fun t ht _ => ho t (Or.inr ht)) b
  simp only [Cycle.mass] at hp
  omega

theorem Outside.at_cut (ho : Outside h p x y) (hi : i ≤ x) (b : Bool) :
    mass h b i = mass p b i := by
  have hp := mass_splice (h:=h) (p:=p) (show 0 ≤ i by omega)
    (fun t _ ht => ho t (Or.inl (by omega))) b
  simpa only [Cycle.mass,Nat.add_zero] using hp

theorem Outside.after (ho : Outside h p x y) (hb : Balanced n h p) (hi : y ≤ i)
    (hin : i ≤ n) (b : Bool) : mass h b i = mass p b i := by
  have hp := mass_splice (h:=h) (p:=p) hin (fun t ht _ => ho t (Or.inr (by omega))) b
  have := hb.at_side b
  omega

end Hughes.Cycle
