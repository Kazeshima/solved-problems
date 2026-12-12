import NextMoment.Splits

/-! When adding a bond, only a disconnected split can give two choices. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {S : Finset E} {f g : V → I} {z z' : I}

private theorem agree (h : G.Lift D u S f z) (h' : G.Lift D u S g z')
    (i : E) (hi : i ∈ D) :
    (site u S i f z (G.l i) = site u S i g z' (G.l i)) ↔
      (site u S i f z (G.r i) = site u S i g z' (G.r i)) := by
  rw [h.edges i hi,h'.edges i hi,(G.lift i).injective.eq_iff]

theorem Lift.unique (h : G.Lift D u S f z) (h' : G.Lift D u S g z')
    (hd : G.Failed U D) (hs : S ⊆ G.star D u) (hu : u ∈ U)
    (hc : ¬∃ p, G.Cut D S p) : z = z' ∧ ∀ v ∈ U, f v = g v := by
  classical
  have cmp : f u = g u ↔ z = z' := by
    by_contra hn
    apply hc
    refine ⟨fun v => f v ≠ g v,by simp [h.root,h'.root],fun i hi => ?_⟩
    have hh := agree h h' i hi
    by_cases hS : i ∈ S
    · rcases (mem_star.mp (hs hS)).2 with hl|hr
      · have hr := (G.loopless i).symm.trans_eq hl
        simp only [site,hS,hl,hr,not_false_eq_true,and_self,if_true,false_and,if_false] at hh
        simpa only [hl,ne_eq,not_iff_not,hS,not_true_eq_false,iff_false,← hh] using hn
      · have hl := (G.loopless i).trans_eq hr
        simp only [site,hS,hl,hr,not_false_eq_true,and_self,if_true,false_and,if_false] at hh
        simpa only [hr,ne_eq,not_iff_not,hS,not_true_eq_false,iff_false,hh] using
          (show ¬(z = z' ↔ f u = g u) from fun he => hn he.symm)
    · simpa only [site,hS,and_false,if_false,ne_eq,not_iff_not,
        not_false_eq_true,iff_true] using hh
  have eq (i : E) (v : V) :
      site u S i f z v = site u S i g z' v ↔ f v = g v := by
    unfold site
    split
    · rename_i h
      rw [h.1,cmp]
    · rfl
  have same : ∀ v ∈ U, f v = g v := by
    intro v hv
    apply (hd.conn (fun t => f t = g t) (fun i hi =>
      (eq i _).symm.trans ((agree h h' i hi).trans (eq i _))) v hv).mp
    exact h.root.trans h'.root.symm
  exact ⟨cmp.mp (same _ hu),same⟩

private theorem restricting (he : e ∉ D) (S : Finset E) :
    ∀ i ∈ D, i ∈ S ↔ i ∈ insert e S := by
  intro i hi
  simp [show i ≠ e from fun h => he (h ▸ hi)]

theorem fork (hd : G.Failed U D) (hu : u ∈ U)
    (he : e ∉ D) (ht : G.Touch u e) (ho : G.l e ∈ U ∧ G.r e ∈ U)
    (hs : S ⊆ G.star D u) (h0 : G.Survives (insert e D) u S)
    (h1 : G.Survives (insert e D) u (insert e S)) :
    (∃ p, G.Cut D S p) ∧ ∃ f z, G.Lift D u S f z := by
  have heS : e ∉ S := fun h => he (mem_star.mp (hs h)).1
  have sub : D ⊆ insert e D := subset_insert ..
  have r0 : ∀ i ∈ D, i ∈ S ↔ i ∈ S := fun _ _ => Iff.rfl
  have r1 := restricting he S
  rcases h0 with ⟨p,hp⟩|⟨f,z,hf⟩ <;> rcases h1 with ⟨q,hq⟩|⟨g,y,hg⟩
  · have eq := (hp.restrict sub r0).unique (hq.restrict sub r1) hd.conn
    have hh := (hp.edges e (mem_insert_self ..)).mpr heS
    have hh' := (eq _ ho.1).symm.trans (hh.trans (eq _ ho.2))
    exact False.elim ((hq.edges e (mem_insert_self ..)).mp hh' (mem_insert_self ..))
  · exact ⟨⟨p,hp.restrict sub r0⟩,g,y,hg.restrict sub r1⟩
  · exact ⟨⟨q,hq.restrict sub r1⟩,f,z,hf.restrict sub r0⟩
  · have hf' := hf.restrict sub r0
    refine ⟨?_,f,z,hf'⟩
    by_contra hn
    obtain ⟨hz,eq⟩ := hf'.unique (hg.restrict sub r1) hd hs hu hn
    have n := hf'.ne hd
    have p0 := hf.edges e (mem_insert_self ..)
    have p1 := hg.edges e (mem_insert_self ..)
    simp only [site,heS,and_false,if_false] at p0
    rcases ht with hl|hr
    · have hr := (G.loopless e).symm.trans_eq hl
      simp only [site,hl,hr,mem_insert_self,and_self,if_true,false_and,if_false] at p1
      rw [← eq _ ho.2,← hz] at p1
      rw [hl] at p0
      exact n ((G.lift e).injective (p0.symm.trans p1))
    · have hl := (G.loopless e).trans_eq hr
      simp only [site,hl,hr,mem_insert_self,and_self,if_true,false_and,if_false] at p1
      rw [← eq _ ho.1,← hz] at p1
      rw [hr] at p0
      exact n (p0.trans p1.symm)

end Cover
end
end NextMoment
