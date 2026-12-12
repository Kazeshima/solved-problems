import Cycle.Flip

/-!
# A closest path using at least two fewer turns
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

def diff (n : Nat) (h p : Path) (e : Bool) : Int :=
  (mass h e n : Int) - mass p e n

theorem diff_not (n : Nat) (h p : Path) (e : Bool) :
    diff n h p (!e) = -diff n h p e := by
  have := mass_pair h e n
  have := mass_pair p e n
  unfold diff
  omega

structure Short (n : Nat) (E : Nat → Prop) (h p : Path) : Prop where
  fits : Fits n E h p
  cut : turns n p + 2 ≤ turns n h

structure Near (n : Nat) (E : Nat → Prop) (h p : Path) (e : Bool) (d : Int)
    : Prop extends Short n E h p where
  pos : 0 < d
  value : diff n h p e = d
  min : ∀ q : Path, Short n E h q → d ≤ diff n h q e ∨ d ≤ -diff n h q e

variable {d : Int}

theorem Least.nearest (hl : Least n E h) (ex : ∃ p, Short n E h p) :
    ∃ p e d, Near n E h p e d := by
  obtain ⟨p,hp,hmin⟩ := smallest (fun t => (diff n h t true).natAbs) ex
  have hne : diff n h p true ≠ 0 := by
    intro hz
    unfold diff at hz
    have hc := hl p hp.fits (by unfold Balanced; omega)
    have := hp.cut
    omega
  by_cases hm : 0 < diff n h p true
  · refine ⟨p,true,_,hp,hm,rfl,?_⟩
    intro q hq
    have := hmin q hq
    omega
  · refine ⟨p,false,-diff n h p true,hp,by omega,diff_not n h p true,?_⟩
    intro q hq
    have := hmin q hq
    have hp' : diff n h q false = -diff n h q true := diff_not n h q true
    omega

theorem Near.no_partial (hn : Near n E h p e d) (hq : Short n E h q)
    {g : Int} (hg : (mass q e n : Int) = mass p e n + g) (ht : g < d) : g ≤ 0 := by
  have hv := hn.value
  have := hn.min q hq
  unfold diff at hv this
  omega

theorem Near.small (hn : Near n E h p e d) (xlt : x < y) (yn : y ≤ n)
    (ex : E x) (ey : E y) (hs : step p x = true ∨ step p y = true)
    (hg : gain p e x y < d) : gain p e x y ≤ 0 := by
  refine hn.no_partial ⟨hn.fits.flip_interval xlt yn ex ey, ?_⟩
    (flip_mass p e (by omega : x ≤ y) yn) hg
  have := flip_cost p xlt yn
  have := hn.cut
  rcases hs with hx | hy
  · have := bit_of_turn hx
    omega
  · have := bit_of_turn hy
    omega

theorem Near.two_less (hn : Near n E h p e d) (xlt : x < y) (yn : y ≤ n)
    (ex : E x) (ey : E y) (hp : 0 < gain p e x y)
    (hg : gain p e x y < d) : turns n p + 2 = turns n h := by
  have := hn.cut
  have := hn.fits.ends.parity
  by_cases ht : turns n (flip p x y) + 2 ≤ turns n h
  · have hb := hn.no_partial ⟨hn.fits.flip_interval xlt yn ex ey, ht⟩
      (flip_mass p e (by omega : x ≤ y) yn) hg
    omega
  have := flip_cost p xlt yn
  omega

theorem Near.separated (hn : Near n E h p e d)
    {s t : Nat} (hx : x < y) (hy : y ≤ n) (ex : E x) (ey : E y)
    (hs : s < t) (ht : t ≤ n) (es : E s) (et : E t)
    (bs : step p s = true) (bt : step p t = true)
    (hd : y < s ∨ t < x) (hg : gain p e x y + gain p e s t < d) :
    gain p e x y + gain p e s t ≤ 0 := by
  have hf := (hn.fits.flip_interval hx hy ex ey).flip_interval hs ht es et
  refine hn.no_partial ⟨hf, ?_⟩ ?_ hg
  · have h₁ := flip_cost p hx hy
    have h₂ := flip_cost (flip p x y) hs ht
    rw [flip_step_other p (by omega : s ≠ x) (by omega),
        flip_step_other p (by omega : t ≠ x) (by omega), bs, bt, bit_true] at h₂
    have := hn.cut
    omega
  · rw [flip_mass _ _ (by omega : s ≤ t) ht, gain_unchanged p e (by omega : s ≤ t)
      (by omega : t ≤ x ∨ y ≤ s), flip_mass p e (by omega : x ≤ y) hy]
    omega

end Hughes.Cycle
