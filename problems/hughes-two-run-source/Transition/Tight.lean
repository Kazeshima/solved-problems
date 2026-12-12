import Marker.Free

/-!
# Expansions with an unchanged final gap

Each added letter lies in a gap before a native nonconstant letter.
Even a competing mask using just a prefix of the same native source
must supply at least the displayed number of added letters.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

inductive Tight (x : α) : List α → List α → Nat → Nat → Prop
  | last (a : Nat) : Tight x (run x a) (run x a) 0 0
  | gap {v w p d} (a b : Nat) (z : α) (hz : z ≠ x) (h : Tight x v w p d) :
      Tight x (run x a++z::v) (run x (a+b)++z::w) (b+p) (occupied b+d)

namespace Tight

theorem expansion (h : Tight x V W p d) : Expansion x V W p d := by
  induction h with
  | last a => exact Expansion.last a 0
  | gap a b z hz _ ih => exact ih.gap a b z hz

theorem cap (h : Tight x V W p d) (hu : Weave (run x i) A W)
    (hv : V++B=A++C) : p ≤ i := by
  obtain ⟨e,he⟩ := hu.expand
  clear hu
  induction h generalizing i e A with
  | last => omega
  | @gap v w p d a b t ht h ih =>
    generalize hW : run x (a+b)++t::w = W at he
    cases he with
    | last a p =>
      have : t=x := run_mem (by rw [← hW]; simp)
      contradiction
    | @gap a' s' p' d' j l u hz hf =>
      simp only [List.append_assoc,List.cons_append] at hv
      obtain ⟨rfl,rfl,hv'⟩ := run_compare ht hz hv
      obtain ⟨h₁,_,rfl⟩ := run_compare ht ht hW
      have hh := ih hv' d' hf
      omega

theorem prepend (h : Tight x V W p d) : Tight x (x::V) (x::W) p d := by
  cases h with
  | last a => simpa [run_succ] using last (x:=x) (a+1)
  | gap a b z hz h => simpa [Nat.succ_add,run_succ] using h.gap (a+1) b z hz

theorem plain (x : α) (V : List α) : Tight x V V 0 0 := by
  induction V with
  | nil => exact last 0
  | cons t V ih =>
    by_cases ht : t=x
    · subst t
      exact ih.prepend
    · simpa [occupied] using ih.gap 0 0 t ht

private theorem pad (h : Insert d V W S) (B : List α) : Insert d V (B++W) (B++S) := by
  induction B with
  | nil => exact h
  | cons z B ih => exact cons_base ih z

theorem slots (h : Tight x V W p d) : Insert d (run x p) V W := by
  induction h with
  | last a => exact Insert.zero _
  | @gap v w p d a b z hz h ih =>
    cases b with
    | zero =>
      simpa [occupied] using pad ih (run x a++[z])
    | succ b =>
      rw [run_add x a, run_add x (b+1)]
      have ht : Insert d (run x p) (z::v) (z::w) := cons_base ih z
      simpa [occupied,Nat.add_comm 1] using Insert.step (run x a) (run x (b+1)) ht

end Tight
end Hughes.Gap.Transition
