import Cycle.Reflect

/-!
# Exact exchanges without changing the chosen minimum mask

Two free turns in the selected triple suffice. When these are the two
outside turns, reflection also transports a hypothetical better competitor.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

variable {α : Type} {g : Streams α}

theorem free_reflect (hg : Coherent g) (ex : free g h x) (ez : free g h z)
    (hx : x ≤ i) (hz : i ≤ z) :
    free g h i ↔ free g (reflect h x z) (x+z-i) := by
  let k := x+z-i
  have ha (b : Bool) : mass (reflect h x z) b k + mass h b i =
      mass h b x + mass h b z := by
    have := reflect_mass h b (by unfold k; omega : x ≤ k) (by unfold k; omega : k ≤ z)
    rwa [show x+z-k=i by unfold k;omega] at this
  have h₁ := ha true
  have h₂ := ha false
  change _ ↔ free g (reflect h x z) k
  unfold free headAt at *
  rw [←hg.shift true false (mass h true i) _ (mass h false x + mass h true z)]
  rw [←hg.shift true false (mass (reflect h x z) true k) _
    (mass h true i + mass h false i)]
  rw [show mass (reflect h x z) true k + (mass h true i + mass h false i) =
    mass h true x + (mass h true z + mass h false i) by omega]
  rw [show mass (reflect h x z) false k + (mass h true i + mass h false i) =
    mass h false z + (mass h false x + mass h true i) by omega]
  rw [(hg.shift true false _ _ (mass h true z + mass h false i)).mpr ex,
    ← (hg.shift true false _ _ (mass h false x + mass h true i)).mpr ez]
  rw [show mass h false x + (mass h true z + mass h false i) =
    mass h false i + (mass h false x + mass h true z) by omega,
    show mass h true z + (mass h false x + mass h true i) =
    mass h true i + (mass h false x + mass h true z) by omega]
  exact eq_comm

theorem Triple.reflection (ht : Triple n h x y z) (hg : Coherent g)
    (ex : free g h x) (ez : free g h z)
    (hf : Fits n (free g (swap h x y z)) (swap h x y z) q) :
    Fits n (free g h) h (reflect q x z) := by
  have hx := ht.left.lt
  have hy := ht.right.lt
  have hz := ht.le
  have hq := (reflect_out q x z).ends hz
  have hh := (swap_out h x y z).ends hz
  refine ⟨⟨(hh.1.symm.trans hf.ends.1).trans hq.1.symm,
    (hh.2.symm.trans hf.ends.2).trans hq.2.symm⟩,?_⟩
  intro i hi hne
  by_cases ho : i < x ∨ z < i
  · have ne := fun eh => hne ((ht.remote g i hi ho).mpr eh)
    have hd : step (reflect q x z) i = step q i :=
      step_congr (reflect_out q x z _ (by omega)) (reflect_out q x z _ (by omega))
    exact ((ht.outside_step ho).symm.trans (hf.fixed i hi ne)).trans hd.symm
  have hi₀ : i ≠ x := by rintro rfl; contradiction
  have hi₁ : i ≠ z := by rintro rfl; contradiction
  rw [reflect_step q (by omega : x < i) (by omega : i < z)]
  have he := free_reflect hg ex ez (by omega : x ≤ i) (by omega)
  rw [ht.reflected] at he
  rw [←hf.fixed _ (by omega : x+z-i ≤ n) (fun u => hne (he.mpr u)),
      ←ht.reflected,reflect_step h (by omega : x < x+z-i) (by omega),
      show x+z-(x+z-i) = i by omega]

theorem Triple.outer_exact (ht : Triple n h x y z) (hg : Coherent g)
    (hl : Least n (free g h) h) (ex : free g h x) (ez : free g h z) :
    Least n (free g (swap h x y z)) (swap h x y z) := by
  intro q hq hbal
  have hx := ht.left.lt
  have hy := ht.right.lt
  have hb : Balanced n h (reflect q x z) :=
    Eq.trans ht.balanced (Eq.trans hbal (reflect_balance q (by omega) ht.le))
  have := hl _ (ht.reflection hg ex ez hq) hb
  have := reflect_budget q (by omega : x < z) ht.le
  have := ht.swapped_turns
  omega

def TwoFree (E : Nat → Prop) (x y z : Nat) : Prop :=
  (E x ∧ E y) ∨ (E y ∧ E z) ∨ (E x ∧ E z)

theorem Triple.exact (ht : Triple n h x y z) (hg : Coherent g)
    (hm : Minimal n g h) (he : TwoFree (free g h) x y z) :
    Minimal n g (swap h x y z) := by
  have hl := hg.minimum_iff.mp hm
  apply hg.minimum_iff.mpr
  by_cases eout : free g h x ∧ free g h z
  · exact ht.outer_exact hg hl eout.1 eout.2
  have hex : ∃ p, Short n (free g h) h p := by
    have hh : ∃ i j, i < j ∧ j ≤ n ∧ free g h i ∧ free g h j ∧
        step h i = true ∧ step h j = true := by
      rcases he with ⟨ex,ey⟩ | ⟨ey,ez⟩ | hv
      · exact ⟨_,_,ht.left.lt,Nat.le_trans (Nat.le_of_lt ht.right.lt) ht.le,
          ex,ey,ht.left.first,ht.left.last⟩
      · exact ⟨_,_,ht.right.lt,ht.le,ey,ez,ht.right.first,ht.right.last⟩
      contradiction
    obtain ⟨i,j,hij,hj,ei,ej,bi,bj⟩ := hh
    refine ⟨flip h i j,(Fits.refl h).flip_interval hij hj ei ej,?_⟩
    have := flip_cost h hij hj
    rw [bi,bj,bit_true] at this
    omega
  obtain ⟨p,e,d,hn⟩ := hl.nearest hex
  have hr : Ready n (free g h) h p h e d :=
    ⟨hn,Fits.refl _,rfl,rfl,by rw [←hn.value];exact hg.spacing hn.fits e⟩
  rcases he with ⟨ex,ey⟩ | ⟨ey,ez⟩ | hv
  · exact (hr.left_pair ht ex ey).2 _ (ht.remote g)
  · exact (hr.right_pair ht ey ez).2 _ (ht.remote g)
  contradiction

end Hughes.Cycle
