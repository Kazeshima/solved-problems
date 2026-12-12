import Cycle.Select
import Cycle.Flip

/-!
# At most one free turn

If cancelling two free turns is impossible, take a triple containing the
only possible free turn. Its replacement leaves at most one.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

def Remote (n x z : Nat) (E F : Nat → Prop) : Prop :=
  ∀ i, i ≤ n → (i < x ∨ z < i) → (E i ↔ F i)

def Good (n : Nat) (E : Nat → Prop) (h : Path) (x y z : Nat) : Prop :=
  Triple n h x y z ∧ ∀ F, Remote n x z E F → Least n F (swap h x y z)

theorem sparse_least (n : Nat) (E : Nat → Prop) (h : Path) (x : Nat)
    (hs : ∀ i, i ≤ n → E i → step h i = true → i = x) : Least n E h := by
  intro p hp _
  have aux (i : Nat) (hi : i ≤ n+1) : cost h i ≤ cost p i + if x < i then 1 else 0 := by
    induction i with
    | zero => simp [cost]
    | succ i ih =>
      have hh := ih (by omega)
      rw [cost,cost]
      by_cases he : x = i
      · have := bit_le (step h i)
        subst i
        simp at hh ⊢
        omega
      have hv : bit (step h i) ≤ bit (step p i) := by
        cases hh : step h i
        · simp
        have hne : ¬ E i := fun hi' => he ((hs i (by omega) hi' hh).symm)
        rw [← hp.fixed i (by omega) hne, hh]
        exact Nat.le_refl _
      split <;> split at hh <;> omega
  have hh := aux _ (Nat.le_refl _)
  have he := hp.ends.parity
  unfold turns at *
  split at hh <;> omega

theorem sparse_triple (hr : 3 ≤ turns n h)
    (hs : ¬ ∃ p, Fits n E h p ∧ turns n p + 2 ≤ turns n h) :
    ∃ x y z, Good n E h x y z := by
  have he : ∃ x y z, Triple n h x y z ∧
      ∀ i, i ≤ n → E i → step h i = true → x ≤ i ∧ i ≤ z := by
    by_cases hw : ∃ i, i ≤ n ∧ E i ∧ step h i = true
    · obtain ⟨i,hi,ei,bi⟩ := hw
      obtain ⟨x,y,z,ht,hx,hz⟩ := turn_triple hi bi hr
      have uniq (a b : Nat) (hab : a < b) (hb : b ≤ n) (ea : E a) (eb : E b)
          (ba : step h a = true) (bb : step h b = true) : False := by
        refine hs ⟨flip h a b,(Fits.refl h).flip_interval hab hb ea eb,?_⟩
        have := flip_cost h hab hb
        rw [ba,bb,bit_true] at this
        omega
      refine ⟨_,_,_,ht,?_⟩
      intro j hj ej bj
      by_cases hlt : i < j
      · exact False.elim (uniq i j hlt hj ei ej bi bj)
      by_cases hgt : j < i
      · exact False.elim (uniq j i hgt hi ej ei bj bi)
      omega
    obtain ⟨x,y,z,ht⟩ := any_triple hr
    exact ⟨_,_,_,ht,fun i hi ei bi => False.elim (hw ⟨i,hi,ei,bi⟩)⟩
  obtain ⟨x,y,z,ht,hcover⟩ := he
  refine ⟨x,y,z,ht,?_⟩
  intro F hF
  apply sparse_least _ _ _ (middle x y z)
  intro i hi ei bi
  by_cases ho : i < x ∨ z < i
  · have := hcover i hi ((hF i hi ho).mpr ei) ((ht.outside_step ho).symm.trans bi)
    omega
  exact ht.sole (by omega) (by omega) bi

end Hughes.Cycle
