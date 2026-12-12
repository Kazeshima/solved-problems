import Cycle.Heads

/-!
# Periods from a compatible path

The terminal head of either source is fixed, even if a compatible path uses
a different number of its letters. Simultaneous cancellation transports
that identity to any other cut.
-/

namespace Hughes.Cycle



variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e : Bool}

theorem Coherent.shift (hg : Coherent g) (a b : Bool) (x y k : Nat) :
    g a (x+k) = g b (y+k) ↔ g a x = g b y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,Nat.add_succ,hg a b,ih]

theorem Coherent.transfer (hg : Coherent g) (q : Path) (e : Bool)
    (hp : g e i = g e j) (hv : gain q e x y = (j:Int)-i) :
    free g q x ↔ free g q y := by
  rw [free_iff _ _ _ e,free_iff g q y e]
  unfold headAt
  rw [← hg.shift _ _ (mass q e x) _ (mass q (!e) y + i),
      ← hg.shift _ _ (mass q e y) _ (mass q (!e) x + i)]
  unfold gain at hv
  have hh : g e (mass q e x + (mass q (!e) y + i)) =
      g e (mass q e y + (mass q (!e) x + i)) := by
    rw [show mass q e x + (mass q (!e) y + i) = j + (mass q e y + mass q (!e) x) by omega,
      show mass q e y + (mass q (!e) x + i) = i + (mass q e y + mass q (!e) x) by omega]
    exact (hg.shift _ _ _ _ _).mpr hp.symm
  rw [hh, show mass q (!e) x + (mass q (!e) y + i) =
    mass q (!e) y + (mass q (!e) x + i) by omega]

theorem Coherent.spacing (hg : Coherent g) (hf : Fits n (free g h) h p) (e : Bool) :
    Spaced n (free g h) h (diff n h p e) := by
  intro q hq b x y hx hy hd
  rw [(hq.coupled hg (by omega : x ≤ n)).tie,(hq.coupled hg hy).tie]
  have ht := hf.terminal hg b
  have hh : gain q b x y = 0 ∨ gain q b x y = diff n h p b ∨
      gain q b x y = -diff n h p b := by
    by_cases he : b = e
    · subst b; exact hd
    rw [same_or_not he] at hd
    rw [same_or_not he,diff_not]
    omega
  unfold diff at hh
  rcases hh with hz | hp | hn
  · exact hg.transfer q b (rfl : g b 0 = g b 0) (by omega)
  · exact hg.transfer q b ht.symm hp
  · exact hg.transfer q b ht (by omega)

theorem Triple.remote (ht : Triple n h x y z) (g : Streams α) :
    Remote n x z (free g h) (free g (swap h x y z)) := by
  intro i hi ho
  have hh : ∀ b, mass (swap h x y z) b i = mass h b i := by
    intro b
    rcases ho with h₁ | h₂
    · exact (swap_out h x y z).at_cut (Nat.le_of_lt h₁) b
    exact (swap_out h x y z).after (show Balanced n (swap h x y z) h from
      Eq.symm ht.balanced) (Nat.le_of_lt h₂) hi b
  simp only [free,headAt,hh]

def Minimal (n : Nat) (g : Streams α) (h : Path) : Prop :=
  ∀ p : Path, Ends n h p → Balanced n h p → SameOutput n g h p → turns n h ≤ turns n p

theorem Coherent.minimum_iff (hg : Coherent g) :
    Minimal n g h ↔ Least n (free g h) h := by
  constructor
  · intro hm p hf hb
    exact hm p hf.ends hb (hf.output hg)
  intro hl p he hb ho
  exact hl p (ho.fits hg he hb) hb

theorem Coherent.exchange (hg : Coherent g) (hm : Minimal n g h) (hr : 3 ≤ turns n h) :
    ∃ p x y z, Ends n h p ∧ Balanced n h p ∧ SameOutput n g h p ∧
    turns n p = turns n h ∧ Triple n p x y z ∧ Minimal n g (swap p x y z) ∧
    turns n (swap p x y z) + 2 = turns n h := by
  have hl := hg.minimum_iff.mp hm
  obtain ⟨p,x,y,z,hw⟩ := descent hl hr (fun _ hf e => hg.spacing hf e)
  have ht := hw.good.1
  refine ⟨p,x,y,z,hw.fits.ends,hw.same,hw.fits.output hg,hw.count,ht,
    hg.minimum_iff.mpr (hw.good.2 _ ?_), ht.swapped_turns.trans hw.count⟩
  intro i hi ho
  exact (hw.fits.coupled hg hi).tie.trans (ht.remote g i hi ho)

end Hughes.Cycle
