import Marker.Charge

/-!
# Controlling the last gap

Appending a non-x letter exposes the last gap and charges it if
enlarged. It is also possible to append native and extra x's there
without changing the current charge.
-/

namespace Hughes.Gap.Expansion
variable {α : Type} {x z : α} {v w : List α} {d p : Nat}

theorem close (h : Expansion x v w p d) (hp : d = p) (hz : z ≠ x) :
    Expansion x (v++[z]) (w++[z]) p d := by
  induction h with
  | last a p =>
    subst p
    simpa [occupied] using (last 0 0).gap (x:=x) a 0 z hz
  | @gap v w p d a b t ht h ih =>
    have hd : d ≤ p := by
      classical
      exact h.bounds.1
    have hh : d = p := by
      unfold occupied at hp
      split at hp <;> omega
    simpa using (ih hh).gap a b t ht

theorem grow (h : Expansion x v w p d) (hz : z ≠ x) :
    Expansion x (v++[z]) (w++[x,z]) (p+1) (d+1) := by
  induction h with
  | last a p =>
    have hh := (last (x:=x) 0 0).gap a (p+1) z hz
    rw [← Nat.add_assoc,run_end] at hh
    simpa [occupied] using hh
  | gap a b t ht h ih =>
    simpa [Nat.add_assoc] using ih.gap a b t ht

theorem stretch (h : Expansion x v w p d) (i j : Nat) :
    Expansion x (v++run x i) (w++run x (i+j)) (p+j) d := by
  induction h with
  | last a p =>
    rw [← run_add,← run_add,show a+p+(i+j) = a+i+(p+j) by omega]
    exact last _ _
  | gap a b t ht h ih =>
    simpa [Nat.add_assoc] using ih.gap a b t ht

theorem stretch' (h : Expansion x v w p d) (i j : Nat) (hij : i ≤ j) :
    Expansion x (v++run x i) (w++run x j) (p+(j-i)) d := by
  simpa [Nat.add_sub_of_le hij] using h.stretch i (j-i)

theorem charge_next (h : Expansion x v w p d) {i j : Nat} (hij : i < j) (hz : z ≠ x) :
    ∃ q, Expansion x (v++run x i++[z]) (w++run x j++[z]) q (d+1) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [run_end]
    exact ⟨_,by simpa using (h.stretch' i j (by omega)).grow hz⟩

end Hughes.Gap.Expansion
