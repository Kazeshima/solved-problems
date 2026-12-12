import Cycle.Portion

/-!
# Exact descent for coherent streams in ordinary mask notation

The two nonempty portions are entire neighbouring runs. The outside tag checks
also cover the first and last block of a mask.
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

structure BlockMove (l r : Bool) (m s : Mask α) : Prop where
  blocks : ∃ (L R : Mask α) (b : Bool) (X Y : List α), X ≠ [] ∧ Y ≠ [] ∧
    backTag l L = !b ∧ frontTag r R = b ∧
    m = L ++ ink b X ++ ink (!b) Y ++ R ∧
    s = L ++ ink (!b) Y ++ ink b X ++ R

theorem BlockMove.projections (hm : BlockMove l r m s) (a : Bool) :
    readSide a m = readSide a s := by
  obtain ⟨L,R,b,X,Y,_,_,_,_,h₁,h₂⟩ := hm.blocks
  rw [h₁,h₂]
  cases a <;> cases b <;> simp

theorem Triple.move (ht : Triple n h x y z) (g : Streams α) :
    BlockMove (h 0) (h (n+1)) (trail g h n) (trail g (swap h x y z) n) := by
  have hx := ht.left.lt
  have hy := ht.right.lt
  have hz := ht.le
  let b := !h x
  have h₂ : Flat h y z (!b) := by simpa [b] using ht.second
  have hp := flat_chunk g h (Nat.le_of_lt hx) (Nat.le_of_lt hy) hz ht.left.flat h₂
  have hs := flat_chunk g (swap h x y z) (Nat.le_of_lt ht.mid.1) (Nat.le_of_lt ht.mid.2)
    hz ht.swapped_first ht.swapped_last
  have ho := swap_out h x y z
  have hb : Balanced n (swap h x y z) h := Eq.symm ht.balanced
  rw [ho.front g, ho.tail hb g hz, ho.at_cut (Nat.le_refl x), ho.at_cut (Nat.le_refl x),
    show middle x y z - x = z-y by unfold middle; omega,
    show z - middle x y z = y-x by unfold middle; omega] at hs
  refine ⟨trail g h x,portion g h z (n-z),b,extent (g b) (mass h b x) (y-x),
    extent (g (!b)) (mass h (!b) x) (z-y),?_,?_,?_,?_,?_,?_⟩
  · intro hn
    have := congrArg List.length hn
    simp [extent] at this
    omega
  · intro hn
    have := congrArg List.length hn
    simp [extent] at this
    omega
  · simp [trail_back,b]
  · rw [portion_front _ _ hz,ht.after]
  · exact hp
  · simpa only [b,Bool.not_not] using hs

theorem Reads.exchange (hh : Reads g m) (hg : Coherent g) (hm : Best l r m)
    (hc : 3 ≤ jumps l r m) :
    ∃ s t, Same m s ∧ Best l r s ∧ BlockMove l r s t ∧ Best l r t ∧
      jumps l r s = jumps l r m ∧ jumps l r t + 2 = jumps l r m := by
  let n := m.length
  let h := encode l r m
  have hl : h 0 = l := rfl
  have hr : h (n+1) = r := encode_right _ _ _ rfl
  have htr : trail g h n = m := trail_encode hh _ _ rfl
  have hc' := trail_turns g h n
  rw [htr,hl,hr] at hc'
  obtain ⟨p,x,y,z,he,hb,ho,ht,h₃,hmin,hcost⟩ :=
    hg.exchange ((hh.best_iff (n:=n) rfl).mp hm) (by change 3 ≤ turns n h; omega)
  change Ends n h p at he
  change turns n p = turns n h at ht
  change turns n (swap p x y z) + 2 = turns n h at hcost
  have h₀ := he.1.symm.trans hl
  have h₁ := he.2.symm.trans hr
  have he' := (swap_out p x y z).ends h₃.le
  have l' := he'.1.trans h₀
  have r' := he'.2.trans h₁
  have hj := trail_turns g p n
  have hk := trail_turns g (swap p x y z) n
  rw [h₀,h₁] at hj
  rw [l',r'] at hk
  have hs : Same m (trail g p n) := by rw [← htr]; exact trail_same hb ho
  refine ⟨_,_,hs,?_,?_,hmin.best l' r',by omega,by omega⟩
  · intro t hst
    have := hm _ (same_trans hs hst)
    omega
  have hu := h₃.move g
  rwa [h₀,h₁] at hu

theorem From.descend (hf : From g u v) (hg : Coherent g) (l r : Bool) :
    HasStep l r u v := by
  rintro c ⟨m,hu,hv,hm,rfl⟩ hc
  obtain ⟨s,t,hs,_,hmove,ht,_,htc⟩ := (hf.reads hu hv).exchange hg hm hc
  exact ⟨t,(hmove.projections true).symm.trans (hs.left.symm.trans hu),
    (hmove.projections false).symm.trans (hs.right.symm.trans hv),ht,by omega⟩

end Hughes.Cycle
