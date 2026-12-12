import Cycle.Few
import Cycle.Erasures

/-!
# Every given minimum mask at degrees two and three
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

theorem Reads.direct (hh : Reads g m) (hg : Coherent g) (hm : Best l r m)
    (hc : 3 ≤ jumps l r m) (hd : jumps l r m ≤ 6) :
    ∃ t, BlockMove l r m t ∧ Best l r t ∧ jumps l r t + 2 = jumps l r m := by
  let n := m.length
  let h := encode l r m
  have hl : h 0 = l := rfl
  have hr : h (n+1) = r := encode_right _ _ _ rfl
  have htr : trail g h n = m := trail_encode hh _ _ rfl
  have hc' := trail_turns g h n
  rw [htr,hl,hr] at hc'
  obtain ⟨x,y,z,ht,hmin⟩ :=
    direct_small hg ((hh.best_iff (n:=n) rfl).mp hm)
      (by change 3 ≤ turns n h; omega) (by change turns n h ≤ 6; omega)
  change Triple n h x y z at ht
  have he' := (swap_out h x y z).ends ht.le
  have l' := he'.1.trans hl
  have r' := he'.2.trans hr
  have hj := trail_turns g (swap h x y z) n
  rw [l',r'] at hj
  have hv := ht.swapped_turns
  refine ⟨trail g (swap h x y z) n,?_,hmin.best l' r',by omega⟩
  have hu := ht.move g
  rwa [hl,hr,htr] at hu

theorem Reversible.direct (hh : Reversible (ins m) (base m))
    (hm : Best false false m) (hc : 2 ≤ starts false m) (hd : starts false m ≤ 3) :
    ∃ t, BlockMove false false m t ∧ ins t = ins m ∧ base t = base m ∧
      starts false t + 1 = starts false m ∧
      Exact (starts false m-1) (ins m) (base m) (showWord t) := by
  have hh' : 3 ≤ jumps false false m := by rw [jump_even]; omega
  have hj : jumps false false m ≤ 6 := by rw [jump_even]; omega
  have hs : ∃ g, Coherent g ∧ Reads g m := by
    cases hu : ins m with
    | nil =>
      have := empty_small (a:=true) hu false false
      omega
    | cons a u =>
      cases hv : base m with
      | nil =>
        have := empty_small (a:=false) hv false false
        omega
      | cons b v =>
        rw [hu,hv] at hh
        obtain ⟨g,hg,hf⟩ := hh.streams
        exact ⟨g,hg,hf.reads hu hv⟩
  obtain ⟨g,hg,hf⟩ := hs
  obtain ⟨t,hmove,ht,hcost⟩ := hf.direct hg hm hh' hj
  rw [jump_even,jump_even] at hcost
  have he := ht.exact (show starts false t = starts false m-1 by omega) (by omega)
  have hu : ins t = ins m := (hmove.projections true).symm
  have hv : base t = base m := (hmove.projections false).symm
  rw [hu,hv] at he
  exact ⟨t,hmove,hu,hv,by omega,he⟩

end Hughes.Cycle
