import PauliPeriod.Fusion
import PauliPeriod.Jumps

/-! Disjoint triangular permutations and passage of lower bounds to
larger systems. -/

namespace PauliPeriod

variable {V W ι κ : Type} [AddCommGroup V] [AddCommGroup W]

def Flag.parallel (D : Flag V ι) (E : Flag W κ) : Flag (V × W) (ι ⊕ κ) where
  size := D.size+E.size
  rank := Sum.elim D.rank E.rank
  bound := by
    rintro (i|i)
    · exact (D.bound i).trans_le (Nat.le_add_right _ _)
    · exact (E.bound i).trans_le (Nat.le_add_left _ _)
  bit := Sum.elim (fun i x => D.bit i x.1) (fun i x => E.bit i x.2)
  add := by
    rintro (i|i) x y
    · exact D.add i x.1 y.1
    · exact E.add i x.2 y.2
  sep x y e := Prod.ext (D.sep _ _ (fun i => e (.inl i))) (E.sep _ _ (fun i => e (.inr i)))

variable {p : Equiv.Perm V} {q : Equiv.Perm W} {D : Flag V ι} {E : Flag W κ}

theorem Flag.Tri.join (h : D.Tri p) (e : E.Tri q) :
    (D.parallel E).Tri (joinPerm p q) := by
  rintro (i|i) x y w
  · exact h i x.1 y.1 (fun j l => w (.inl j) l)
  · exact e i x.2 y.2 (fun j l => w (.inr j) l)

theorem translate_iff :
    Translation (joinPerm p q) ↔ Translation p ∧ Translation q := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨⟨a,fun x => congrArg Prod.fst (h (x,0))⟩,⟨b,fun y => congrArg Prod.snd (h (0,y))⟩⟩
  · rintro ⟨⟨a,h⟩,⟨b,e⟩⟩
    exact ⟨(a,b),fun x => Prod.ext (h x.1) (e x.2)⟩

variable [Module Bit V] [Module Bit W]

omit [Module Bit V] [Module Bit W] in
theorem period_join {m : ℕ} (a : Translation (p^(2^(m+1))))
    (b : Translation (q^(2^(m+1))))
    (h : ¬ (Translation (p^(2^m)) ∧ Translation (q^(2^m)))) :
    Period (pauli _) (m+1) (Mon.pure (joinPerm p q)) := by
  rw [period_succ,← map_pow,← map_pow,join_pow,join_pow,pure_pauli,pure_pauli,
    translate_iff,translate_iff]
  exact ⟨⟨a,b⟩,h⟩

theorem jump_join [Finite V] [Finite W] {m r : ℕ}
    (a : ExactLevel (pauli _) 3 (Mon.pure p))
    (b : Stage (pauli _) 2 (Mon.pure q))
    (u : D.Tri p) (v : E.Tri q)
    (t : Period (pauli _) m (Mon.pure (joinPerm p q)))
    (d : V) (w : ¬ Translation ((p * translate d)^(2^r))) :
    Jump (joinPerm p q) m (r+3) := by
  refine ⟨exact_join a b, t,exact_at_least (u.join v).controlled.member ?_⟩
  rw [level_succ]
  intro e
  have g := control_lower_translate e (d,0)
  rw [show translate (d,(0 : W)) = joinPerm (translate d) (translate 0) from rfl,
    join_mul,join_pow,translate_iff] at g
  exact w g.1

theorem translation_one (V : Type) [AddCommGroup V] : Translation (1 : Equiv.Perm V) :=
  ⟨0,fun _ => (add_zero _).symm⟩

end PauliPeriod
