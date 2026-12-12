import NoGap.DualWitness

/-!
# Comparing enlargements of constant gaps

When two expansions agree on prefixes of the base and of the
output, every gap followed by a non-x letter in the shorter
projection makes the same contribution to both charges.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {a b d e p q : Nat} {u v w s : List α}

theorem run_compare (hx : y ≠ x) (hz : z ≠ x)
    (h : run x a++y::v = run x b++z::w) :
    a = b ∧ y = z ∧ v = w := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl,List.cons.inj h⟩
    | succ b =>
      rw [run_succ] at h
      exact False.elim (hx (List.cons.inj h).1)
  | succ a ih =>
    rw [run_succ] at h
    cases b with
    | zero => exact False.elim (hz (List.cons.inj h.symm).1)
    | succ b =>
      rw [run_succ x b] at h
      obtain ⟨rfl,rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl,rfl⟩

namespace Expansion

theorem weave (h : Expansion x v w p d) : Weave (run x p) v w := by
  induction h with
  | last a p =>
    rw [run_add,run_swap]
    simpa using (Weave.only (run x a)).prepend (run x p)
  | gap a b z hz h ih =>
    rw [run_add x b,run_add x a]
    simpa using (((ih.right z).prepend (run x b)).swap.prepend (run x a)).swap

theorem length (h : Expansion x v w p d) : w.length = p + v.length := by
  simpa using h.weave.length

theorem saturated (h : Expansion x v w p d) (hp : d = p) :
    ∀ a b, a.getLast? = b.getLast? →
      (a++v).getLast? = (b++w).getLast? := by
  induction h with
  | last c p =>
    intro a b hab
    subst p
    simp [List.getLast?_append,hab]
  | @gap v w p d i j z hz h ih =>
    intro a b hab
    have hd : d ≤ p := by
      classical
      exact h.bounds.1
    have ht : d = p := by
      unfold occupied at hp
      split at hp <;> omega
    simpa using ih ht (a++run x i++[z]) (b++run x (i+j)++[z]) (by simp)

variable [DecidableEq α]

theorem other_eq (h : Expansion x v w p d) : other x w = other x v := by
  induction h <;> simp [other, *]

theorem mono (h : Expansion x v w p d) (h' : Expansion x u s q e)
    {v' w' u' s' : List α} (hb : v++v' = u++u') (ho : w++w' = s++s')
    (hle : other x w ≤ other x s) : d ≤ e := by
  induction h generalizing u s q e with
  | last => omega
  | @gap v w p d a b t ht h ih =>
    cases h' with
    | last => simp [other,ht] at hle
    | @gap u s q e c f z hz h' =>
      simp only [List.append_assoc,List.cons_append] at hb ho
      obtain ⟨rfl,rfl,hb'⟩ := run_compare ht hz hb
      obtain ⟨ha,_,ho'⟩ := run_compare ht ht ho
      obtain rfl : b = f := by omega
      simp [other,ht] at hle
      have := ih h' hb' ho' hle
      omega

end Expansion
end Hughes.Gap
