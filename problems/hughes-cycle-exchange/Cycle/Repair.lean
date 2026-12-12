import Cycle.Sparse
import Cycle.Tight

/-!
# Excluding every cheaper competitor

A hypothetical competitor on the exchanged path can be repaired by replacing
two adjacent runs. A repair with count error strictly below d contradicts the
extremal choice of the reference path.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

variable {d : Int} {w : Path}

structure Ready (n : Nat) (E : Nat → Prop) (h p w : Path) (e : Bool)
    (d : Int) : Prop extends Near n E h p e d where
  matchW : Fits n E h w
  same : Balanced n h w
  count : turns n w = turns n h
  gap : Spaced n E h d

def Repaired (n : Nat) (E : Nat → Prop) (w q : Path) (x z : Nat)
    (d : Int) (b : Bool) (t : Nat) : Prop :=
  x ≤ t ∧ t ≤ z ∧
  (-d < diff n (patch q x t z b) q b ∧ diff n (patch q x t z b) q b < d) ∧
  ∀ i, x ≤ i → i ≤ z → ¬ E i → step w i = step (patch q x t z b) i

theorem Ready.good (hr : Ready n E h p w e d) (ht : Triple n w x y z)
    (repair : ∀ q : Path, ∃ b t, Repaired n E w q x z d b t) : Good n E w x y z := by
  refine ⟨ht,?_⟩
  intro F hF q hq hbal
  by_cases hh : turns n (swap w x y z) ≤ turns n q
  · exact hh
  obtain ⟨b,t,ha,hb,⟨hl,hu⟩,hfix⟩ := repair q
  let j := patch q x t z b
  have hf : Fits n E h j := by
    refine hr.matchW.trans ⟨?_,?_⟩
    · have hp := (patch_out q x t z b).ends ht.le
      have hw := (swap_out w x y z).ends ht.le
      exact ⟨(hw.1.symm.trans hq.ends.1).trans hp.1.symm,
        (hw.2.symm.trans hq.ends.2).trans hp.2.symm⟩
    intro i hi hne
    by_cases ho : i < x ∨ z < i
    · have ne : ¬ F i := fun f => hne ((hF i hi ho).mpr f)
      have hd : step j i = step q i :=
        step_congr (patch_out q x t z b _ (by omega)) (patch_out q x t z b _ (by omega))
      exact ((ht.outside_step ho).symm.trans (hq.fixed i hi ne)).trans hd.symm
    exact hfix i (by omega) (by omega) hne
  have hc : turns n j + 2 ≤ turns n h := by
    have := hq.symm.ends.improve (Nat.lt_of_not_ge hh)
    have := ht.swapped_turns
    have := hr.count
    have := hf.ends.parity
    have hpatch : turns n j ≤ turns n q + 3 := patch_cost q ha hb b ht.le
    omega
  have hv := hr.min j ⟨hf,hc⟩
  have hm : Balanced n h q := Eq.trans hr.same (Eq.trans ht.balanced hbal)
  have he := hm.at_side e
  change -d < diff n j q b at hl
  change diff n j q b < d at hu
  by_cases heq : b = e
  · subst b
    unfold diff at *
    omega
  have he' := diff_not n j q e
  rw [← same_or_not heq] at he'
  unfold diff at *
  omega

theorem patch_diff (q : Path) (hx : x ≤ y) (hy : y ≤ z) (hz : z ≤ n) (b : Bool) :
    diff n (patch q x y z b) q b =
      ((y:Int)-x) - ((mass q b z : Int) - mass q b x) := by
  have := (patch_out q x y z b).mass_total hz b
  have := (patch_mass q hx hy b).1
  unfold diff
  omega

theorem Ready.short (hr : Ready n E h p w e d) (ht : Triple n w x y z)
    (ex : E x) (hA : (y:Int)-x < d) (hB : (z:Int)-y < d) : Good n E w x y z := by
  apply hr.good ht
  intro q
  let b := q (z+1)
  have hx := ht.left.lt
  have hy := ht.right.lt
  have hz := ht.le
  refine ⟨b,y,Nat.le_of_lt hx,Nat.le_of_lt hy,?_,?_⟩
  · rw [patch_diff q (by omega : x ≤ y) (by omega : y ≤ z) hz b]
    have := mass_mono q b (by omega : x ≤ z)
    have := mass_bounds q b (by omega : x ≤ z)
    omega
  intro i hi hj hne
  have xlt : x < i := by
    by_cases he : x = i
    · subst i; contradiction
    omega
  have h₁ := patch_first q x (Nat.le_of_lt hy) b
  have h₂ := patch_last q (Nat.le_of_lt hx) z b
  by_cases iz : i = z
  · subst i
    rw [ht.right.last]
    symm
    apply step_on.mpr
    rw [h₂ _ hy (Nat.le_refl _), (patch_out q x y z b) _ (Or.inr (Nat.lt_succ_self _))]
    unfold b
    cases q (z+1) <;> decide
  by_cases iy : i = y
  · subst i
    rw [ht.left.last]
    symm
    apply step_on.mpr
    rw [h₁ _ hx (Nat.le_refl _),h₂ _ (Nat.lt_succ_self _) hy]
    cases b <;> decide
  by_cases lt : i < y
  · rw [ht.left.off _ xlt lt,h₁.steady xlt lt]
  rw [ht.right.off i (by omega) (by omega),h₂.steady (by omega : y < i) (by omega)]

end Hughes.Cycle
