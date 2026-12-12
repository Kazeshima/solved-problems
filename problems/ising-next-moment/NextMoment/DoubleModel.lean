import NextMoment.Double

/-! The double model carries one hard bond and two versions of each incident edge. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

variable {k : Option (E × Bool)}

theorem named_cases (hk : k ∈ G.doubleSet A u) (he : nameOf k = some e) :
    (k = primary e ∧ e ∈ A) ∨ (k = extra e ∧ e ∈ G.star A u) := by
  rcases k with _|⟨j,_|_⟩
  · contradiction
  · obtain rfl : j = e := Option.some.inj he
    exact .inl ⟨rfl,primary_double.mp hk⟩
  · obtain rfl : j = e := Option.some.inj he
    exact .inr ⟨rfl,extra_double.mp hk⟩

theorem Model.double (G : Cover V E I) (A : Finset E) (u : V) :
    G.Model A (G.double u) (G.doubleSet A u) (label u) nameOf := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · intro k hk e he
    rcases named_cases hk he with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨h,rfl,rfl,rfl⟩
    · exact ⟨star_sub h,label_redirect ..,label_redirect ..,rfl⟩
  · rintro (_|k) _ he
    · exact ⟨rfl,rfl⟩
    · contradiction
  · rintro (_|j) (_|k) e he hl hr
    · exact False.elim (G.loopless e (hl.symm.trans hr))
    · change u = G.l e at hl
      change k = G.r e at hr
      have hh := (G.loopless e).symm.trans_eq hl.symm
      refine ⟨extra e,⟨extra_double.mpr (mem_star.mpr ⟨he,.inl hl.symm⟩),
        if_pos hl.symm,?_,rfl⟩,?_⟩
      · change redirect u (G.r e) = some k
        rw [redirect,if_neg hh,hr]
      · intro i hi
        rcases named_cases hi.1 hi.2.2.2 with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact False.elim (Option.noConfusion (show some (G.l e) = none from hi.2.1))
        · rfl
    · change j = G.l e at hl
      change u = G.r e at hr
      have hh := (G.loopless e).trans_eq hr.symm
      refine ⟨extra e,⟨extra_double.mpr (mem_star.mpr ⟨he,.inr hr.symm⟩),
        ?_,if_pos hr.symm,rfl⟩,?_⟩
      · change redirect u (G.l e) = some j
        rw [redirect,if_neg hh,hl]
      · intro i hi
        rcases named_cases hi.1 hi.2.2.2 with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact False.elim (Option.noConfusion (show some (G.r e) = none from hi.2.2.1))
        · rfl
    · change j = G.l e at hl
      change k = G.r e at hr
      subst j k
      refine ⟨primary e,⟨primary_double.mpr he,rfl,rfl,rfl⟩,?_⟩
      intro i hi
      rcases named_cases hi.1 hi.2.2.2 with ⟨rfl,_⟩|⟨rfl,hh⟩
      · rfl
      rcases (mem_star.mp hh).2 with h|h
      · have bad : redirect u (G.l e) = some (G.l e) := hi.2.1
        simp [redirect,h] at bad
      · have bad : redirect u (G.r e) = some (G.r e) := hi.2.2.1
        simp [redirect,h] at bad
  · rintro (_|j) (_|k) ne eq
    · exact False.elim (ne rfl)
    · exact ⟨none,mem_insert_self ..,rfl,.inr ⟨congrArg some eq,rfl⟩⟩
    · exact ⟨none,mem_insert_self ..,rfl,.inl ⟨congrArg some eq.symm,rfl⟩⟩
    · exact False.elim (ne (congrArg some eq))

end Cover
end
end NextMoment
