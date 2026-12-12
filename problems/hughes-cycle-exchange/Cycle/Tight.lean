import Cycle.Augment

/-!
# A shortest augmenting interval

The spacing hypothesis below will follow from the common injective successor
of the two streams. No other periodicity input enters this choice.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

def Spaced (n : Nat) (E : Nat → Prop) (h : Path) (d : Int) : Prop :=
  ∀ p : Path, Fits n E h p → ∀ e x y, x ≤ y → y ≤ n →
    (gain p e x y = 0 ∨ gain p e x y = d ∨ gain p e x y = -d) → (E x ↔ E y)

structure Tight (n : Nat) (E : Nat → Prop) (p : Path) (e : Bool)
    (d : Int) (x y : Nat) : Prop extends Window n E x y where
  amount : gain p e x y = d
  middle : ∀ i, x < i → i < y → 0 < gain p e x i ∧ gain p e x i < d

variable {d : Int}

theorem gain_cross (p : Path) (e : Bool) (x : Nat) (hij : i ≤ j)
    (hi : gain p e x i ≤ 0) (hj : 0 < gain p e x j) :
    ∃ t, i ≤ t ∧ t < j ∧ gain p e x t = 0 := by
  obtain ⟨t,⟨hit,hg⟩,hmin⟩ :=
    firstCut (P:=fun t => i ≤ t ∧ 0 < gain p e x t) ⟨j,hij,hj⟩
  have ht := hmin j ⟨hij,hj⟩
  have hlt : i < t := by
    by_cases h : i = t
    · subst t; omega
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  change 0 < gain p e x (s+1) at hg
  have he : gain p e x s ≤ 0 := by
    by_cases h : 0 < gain p e x s
    · have := hmin s ⟨by omega,h⟩
      omega
    omega
  refine ⟨s,by omega,by omega,?_⟩
  have hstep := gain_add p e x s (s+1)
  rw [gain_one] at hstep
  split at hstep <;> omega

theorem Near.tight (hn : Near n E h p e d) (hs : Spaced n E h d) :
    ∃ x y, Tight n E p e d x y := by
  let P := fun t : Nat × Nat =>
    t.1 ≤ t.2 ∧ t.2 ≤ n ∧ E t.1 ∧ d ≤ gain p e t.1 t.2
  obtain ⟨a,b,ha,hg⟩ := hn.augment
  have hex : ∃ t, P t :=
    ⟨(a,b),Nat.le_of_lt ha.lt,ha.le,ha.left,hg⟩
  obtain ⟨⟨x,y⟩,hp,hmin⟩ := smallest (fun t => t.2-t.1) hex
  simp only [P] at hp hmin
  obtain ⟨hxy,hy,ex,hgain⟩ := hp
  have hd := hn.pos
  have hx : x < y := by
    by_cases h : x = y
    · subst y; rw [gain_self] at hgain; omega
    omega
  have hu (t : Nat) (xt : x ≤ t) (ty : t < y) : gain p e x t < d := by
    by_cases h : d ≤ gain p e x t
    · have he := hmin (x,t) ⟨xt,by simpa using Nat.le_trans (Nat.le_of_lt ty) hy,ex,h⟩
      simp only at he
      omega
    omega
  have he : gain p e x y = d := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
    change gain p e x (t+1) = d
    change d ≤ gain p e x (t+1) at hgain
    have := hu t (by omega) (by omega)
    have hw := gain_add p e x t (t+1)
    rw [gain_one] at hw
    split at hw <;> omega
  refine ⟨x,y,⟨hx,hy,ex,(hs p hn.fits e x y hxy hy (Or.inr (Or.inl he))).mp ex⟩,
    he,fun t xt ty => ⟨?_, hu t (Nat.le_of_lt xt) ty⟩⟩
  by_cases hpos : 0 < gain p e x t
  · exact hpos
  obtain ⟨s,ts,sy,hz⟩ := gain_cross p e x (Nat.le_of_lt ty) (by omega) (by omega)
  have es := (hs p hn.fits e x s (by omega) (by omega) (Or.inl hz)).mp ex
  have hh := gain_add p e x s y
  have hg' : d ≤ gain p e s y := by omega
  have hl := hmin (s,y) ⟨Nat.le_of_lt sy,hy,es,hg'⟩
  simp only at hl
  omega

theorem Tight.first (ht : Tight n E p e d x y) (hd : 0 < d) : p (x+1) = !e := by
  have hxy := ht.lt
  have hg : 0 < gain p e x (x+1) := by
    by_cases hy : y = x+1
    · rw [← hy,ht.amount]; exact hd
    exact (ht.middle _ (by omega) (by omega : x+1 < y)).1
  rw [gain_one] at hg
  apply same_or_not
  intro he
  rw [if_pos he] at hg
  omega

theorem Tight.last (ht : Tight n E p e d x y) (hd : 0 < d) : p y = !e := by
  have hxy := ht.lt
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  by_cases hx : x = t
  · subst t; exact ht.first hd
  have hg := (ht.middle t (by omega) (by omega)).2
  have hw := gain_add p e x t (t+1)
  rw [gain_one,ht.amount] at hw
  apply same_or_not
  intro he
  rw [if_pos he] at hw
  omega

end Hughes.Cycle
