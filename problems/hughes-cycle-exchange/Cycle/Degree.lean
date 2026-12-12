import Cycle.Block

/-!
# Positive insertion-degree statements
-/

namespace Hughes.Cycle

open Hughes.Gap

variable {α : Type} {g : Streams α} {n i j k x y z : Nat}
  {h p q : Path} {a b e l r : Bool} {m s t : Mask α} {u v w : List α}

def Exchange (u v : List α) : Prop :=
  ∀ k w, Exact k u v w → 1 < k →
    ∃ m s : Mask α, ins m = u ∧ base m = v ∧ showWord m = w ∧
      starts false m = k ∧ BlockMove false false m s ∧
      ins s = u ∧ base s = v ∧ starts false s = k-1 ∧ Exact (k-1) u v (showWord s)

theorem low_bound (hh : Exact k u v w) (hk : 1 < k)
    (hu : ins m = u) (hv : base m = v) (hw : showWord m = w) :
    k ≤ starts false m := by
  have hm := mask_insert m
  rw [hu,hv,hw] at hm
  by_cases he : 0 < starts false m
  · exact hh.2.2 _ he hm
  have hz : Insert 0 u v w := by rwa [show starts false m = 0 by omega] at hm
  cases hz
  have hd := hh.2.2 1 (by decide) (by simpa using one [] v [])
  omega

theorem exact_mask (hh : Exact k u v w) (hk : 1 < k) :
    ∃ m : Mask α, ins m = u ∧ base m = v ∧ showWord m = w ∧
      Best false false m ∧ starts false m = k := by
  obtain ⟨m,hu,hv,hw,hc⟩ := insert_mask hh.2.1
  have hb := low_bound hh hk hu hv hw
  refine ⟨m,hu,hv,hw,?_,by omega⟩
  intro s hs
  have := low_bound hh hk (hs.left.symm.trans hu) (hs.right.symm.trans hv)
      (hs.word.symm.trans hw)
  rw [jump_even,jump_even]
  omega

theorem Best.exact (hm : Best false false m) (hk : starts false m = k) (hp : 0 < k) :
    Exact k (ins m) (base m) (showWord m) := by
  refine ⟨hp,by rw [←hk]; exact mask_insert m,?_⟩
  intro j _ hj
  obtain ⟨s,hu,hv,hw,hc⟩ := insert_mask hj
  have hh := hm s ⟨hw.symm,hu.symm,hv.symm⟩
  rw [jump_even,jump_even] at hh
  omega

theorem From.exchange (hf : From g u v) (hg : Coherent g) : Exchange u v := by
  intro k w hw hk
  obtain ⟨m,hu,hv,hout,hm,hc⟩ := exact_mask hw hk
  obtain ⟨s,t,hs,_,hmove,ht,hjs,hjt⟩ :=
    (hf.reads hu hv).exchange hg hm (by rw [jump_even]; omega)
  simp only [jump_even] at hjs hjt
  have htu := (hmove.projections true).symm.trans (hs.left.symm.trans hu)
  have htv := (hmove.projections false).symm.trans (hs.right.symm.trans hv)
  have he := ht.exact (show starts false t = k-1 by omega) (by omega)
  change ins t = u at htu
  change base t = v at htv
  rw [htu,htv] at he
  exact ⟨s,t,hs.left.symm.trans hu,hs.right.symm.trans hv,hs.word.symm.trans hout,
    by omega,hmove,htu,htv,by omega,he⟩

theorem HasStep.lower (hs : HasStep false false u v) (ha : Attained u v k) (hk : 1 < k) :
    Attained u v (k-1) := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨m,hu,hv,_,hm,hc⟩ := exact_mask hw hk
  obtain ⟨s,hsu,hsv,hb,ht⟩ :=
    hs _ ⟨m,hu,hv,hm,rfl⟩ (by rw [jump_even]; omega)
  rw [jump_even,jump_even] at ht
  have he := hb.exact (show starts false s = k-1 by omega) (by omega)
  rw [hsu,hsv] at he
  exact ⟨_,he⟩

theorem HasStep.interval (hs : HasStep false false u v) (ha : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k := by
  induction n with
  | zero => intro k _ _; omega
  | succ n ih =>
    intro k hk hkn
    by_cases he : k = n+1
    · exact he.symm ▸ ha
    exact ih (hs.lower ha (by omega)) k hk (by omega)

theorem From.interval (hf : From g u v) (hg : Coherent g) (ha : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k :=
  (hf.descend hg false false).interval ha

end Hughes.Cycle
