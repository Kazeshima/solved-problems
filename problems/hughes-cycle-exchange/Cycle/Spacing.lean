import Cycle.Repair

/-!
# Two consecutive free turns

Choose a single split as close as possible to the competitor's mass. Consecutive
free cuts on a constant run are spaced by at most d once a free endpoint is
known. The selected split need not itself preserve the exact mass.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

variable {d : Int} {w : Path}

theorem Ready.flat_free (hr : Ready n E h p w e d) (ho : Flat w i j a)
    (hi : i ≤ j) (hj : j ≤ n) (hd : (j:Int)-i = d) : E i ↔ E j := by
  apply hr.gap w hr.matchW a i j hi hj
  have := ho.gain_neg hi
  omega

theorem Flat.restrict (hf : Flat h x y a) (hx : x ≤ i) (hy : j ≤ y) :
    Flat h i j a :=
  fun t ht ht' => hf t (by omega) (by omega)

theorem Ready.floor (hr : Ready n E h p w e d) (ht : Triple n w x y z)
    (ex : E x) (ey : E y)
    (hi : x ≤ i) (hj : i ≤ z) : ∃ t, x ≤ t ∧ t ≤ i ∧ E t ∧ (i:Int)-t < d := by
  obtain ⟨t,⟨xt,ti,et⟩,hm⟩ := lastCut (P:=fun t => x ≤ t ∧ t ≤ i ∧ E t) i
    ⟨x,Nat.le_refl _,hi,ex⟩ (fun _ hs => hs.2.1)
  refine ⟨t,xt,ti,et,?_⟩
  have hp := hr.pos
  have hn := ht.le
  by_cases hlt : (i:Int)-t < d
  · exact hlt
  have he : E (t+d.toNat) := by
    by_cases hle : y ≤ i
    · have yt := hm y ⟨Nat.le_of_lt ht.left.lt,hle,ey⟩
      exact (hr.flat_free (ht.right.flat.restrict yt
        (by omega : t+d.toNat ≤ z)) (by omega) (by omega) (by omega)).mp et
    exact (hr.flat_free (ht.left.flat.restrict xt
      (by omega : t+d.toNat ≤ y)) (by omega) (by omega) (by omega)).mp et
  have := hm _ ⟨by omega,by omega,he⟩
  omega

theorem Ready.ceiling (hr : Ready n E h p w e d) (ht : Triple n w x y z)
    (ey : E y) (ez : E z)
    (hi : x ≤ i) (hj : i ≤ z) : ∃ t, i ≤ t ∧ t ≤ z ∧ E t ∧ (t:Int)-i < d := by
  obtain ⟨t,⟨it,tz,et⟩,hm⟩ := firstCut (P:=fun t => i ≤ t ∧ t ≤ z ∧ E t)
    ⟨z,hj,Nat.le_refl _,ez⟩
  refine ⟨t,it,tz,et,?_⟩
  have hp := hr.pos
  have hn := ht.le
  by_cases hlt : (t:Int)-i < d
  · exact hlt
  have he : E (t-d.toNat) := by
    by_cases hle : i ≤ y
    · have ty := hm y ⟨hle,Nat.le_of_lt ht.right.lt,ey⟩
      exact (hr.flat_free (ht.left.flat.restrict
        (by omega : x ≤ t-d.toNat) ty) (by omega) (by omega) (by omega)).mpr et
    exact (hr.flat_free (ht.right.flat.restrict
      (by omega : y ≤ t-d.toNat) tz) (by omega) (by omega) (by omega)).mpr et
  have := hm _ ⟨by omega,by omega,he⟩
  omega

theorem Ready.left_pair (hr : Ready n E h p w e d) (ht : Triple n w x y z)
    (ex : E x) (ey : E y) : Good n E w x y z := by
  apply hr.good ht
  intro q
  let b := q (z+1)
  have hx := ht.left.lt
  have hy := ht.right.lt
  have hz := ht.le
  have := mass_mono q b (by omega : x ≤ z)
  have := mass_bounds q b (by omega : x ≤ z)
  obtain ⟨t,xt,ti,et,hd'⟩ := hr.floor ht ex ey
    (show x ≤ x + mass q b z - mass q b x by omega) (by omega)
  have tz : t ≤ z := by omega
  refine ⟨b,t,xt,tz,?_,?_⟩
  · rw [patch_diff q xt tz hz b]
    have := hr.pos
    omega
  intro i hi hj hne
  have xi : x < i := by
    by_cases he : x = i
    · subst i; contradiction
    omega
  have yi : y ≠ i := by rintro rfl; contradiction
  have mt : t ≠ i := by rintro rfl; contradiction
  have h₁ := patch_first q x tz b
  have h₂ := patch_last q xt z b
  by_cases iz : i = z
  · subst i
    rw [ht.right.last]
    symm
    apply step_on.mpr
    rw [h₂ _ (by omega : t < z) (Nat.le_refl _), (patch_out q x t z b) _ (Or.inr (Nat.lt_succ_self _))]
    unfold b
    cases q (z+1) <;> decide
  have off : step w i = false := by
    by_cases lt : i < y
    · exact ht.left.off _ xi lt
    exact ht.right.off i (by omega) (by omega)
  by_cases lt : i < t
  · rw [off,h₁.steady xi lt]
  rw [off,h₂.steady (by omega : t < i) (by omega)]

theorem Ready.right_pair (hr : Ready n E h p w e d) (ht : Triple n w x y z)
    (ey : E y) (ez : E z) : Good n E w x y z := by
  apply hr.good ht
  intro q
  let b := !q x
  have hx := ht.left.lt
  have hy := ht.right.lt
  have hz := ht.le
  have := mass_mono q b (by omega : x ≤ z)
  have := mass_bounds q b (by omega : x ≤ z)
  obtain ⟨t,it,tz,et,hd'⟩ := hr.ceiling ht ey ez
    (show x ≤ x + mass q b z - mass q b x by omega) (by omega)
  have xt : x ≤ t := by omega
  refine ⟨b,t,xt,tz,?_,?_⟩
  · rw [patch_diff q xt tz hz b]
    have := hr.pos
    omega
  intro i hi hj hne
  have iz : i < z := by
    by_cases he : i = z
    · subst i; contradiction
    omega
  have yi : y ≠ i := by rintro rfl; contradiction
  have mt : t ≠ i := by rintro rfl; contradiction
  have h₁ := patch_first q x tz b
  have h₂ := patch_last q xt z b
  by_cases ix : i = x
  · subst i
    rw [ht.left.first]
    symm
    apply step_on.mpr
    rw [h₁ _ (Nat.lt_succ_self _) (by omega : x+1 ≤ t),
      (patch_out q x t z b) _ (Or.inl (Nat.le_refl _))]
    unfold b
    cases q x <;> decide
  have off : step w i = false := by
    by_cases lt : i < y
    · exact ht.left.off _ (by omega) lt
    exact ht.right.off i (by omega) iz
  by_cases lt : i < t
  · rw [off,h₁.steady (by omega : x < i) lt]
  rw [off,h₂.steady (by omega : t < i) iz]

end Hughes.Cycle
