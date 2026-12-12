import NextMoment.Gap

/-! Separating the factors on a single lifted bond in the physical subset sum. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

open PowerSeries
open HighField
variable [Fintype I] [Fintype V] [DecidableEq I] {d : ℕ} {m : V →₀ ℕ}

variable (P : Parameters E)

variable (G : Cover V E I) (A : Finset E) (sites : Finset (V × I))

theorem slice_prod (v : V) (f : I → ℝ) :
    (∏ p ∈ sites, if p.1 = v then f p.2 else 1) =
      ∏ i : I, if (v,i) ∈ sites then f i else 1 := by
  rw [← prod_filter,← prod_filter]
  refine prod_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨u,i⟩ h
    obtain ⟨hp,hv⟩ := mem_filter.mp h
    change u = v at hv
    subst u
    exact mem_filter.mpr ⟨mem_univ _,hp⟩
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · intro i hi
    exact ⟨(v,i),mem_filter.mpr ⟨(mem_filter.mp hi).2,rfl⟩,rfl⟩

def toll (G : Cover V E I) (P : Parameters E) (sites : Finset (V × I)) (e : E) (i : I) :=
  if ((G.l e,i) ∈ sites ↔ (G.r e,G.lift e i) ∈ sites) then 1 else P.b e

theorem toll_eq (e : E) (i : I) :
    (if (G.l e,i) ∈ sites then P.b e else 1) *
      (if (G.r e,G.lift e i) ∈ sites then P.b e else 1) *
      (if (G.l e,i) ∈ sites then
        if (G.r e,G.lift e i) ∈ sites then 1+P.tau e else 1 else 1) =
    G.toll P sites e i := by
  have hh : P.b e * P.b e * (1+P.tau e) = 1 := by
    have := (P.pos e).ne'
    rw [Parameters.tau]
    field_simp
    ring
  by_cases h : (G.l e,i) ∈ sites <;> by_cases k : (G.r e,G.lift e i) ∈ sites <;>
    simp [h,k,toll,hh]

theorem prod_vertices (e : E) :
    (∏ p ∈ sites, if G.Touch p.1 e then P.b e else 1) =
      (∏ i : I, if (G.l e,i) ∈ sites then P.b e else 1) *
      (∏ i : I, if (G.r e,G.lift e i) ∈ sites then P.b e else 1) := by
  rw [← slice_prod sites (G.l e) (fun _ => P.b e), Equiv.prod_comp (G.lift e)
    (fun j => if (G.r e,j) ∈ sites then P.b e else 1),
    ← slice_prod sites (G.r e) (fun _ => P.b e),← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases h : p.1 = G.l e
  · simp [Touch,h,G.loopless e]
  · simp [Touch,h,Ne.symm h,eq_comm]

theorem prod_target (e : E) (p : V × I) :
    (∏ q ∈ sites, G.pairFactor P.tau p q e) =
      if p.1 = G.l e then
        if (G.r e,G.lift e p.2) ∈ sites then 1+P.tau e else 1 else 1 := by
  by_cases hl : p.1 = G.l e
  · rw [if_pos hl,← prod_ite_eq' sites _ (fun _ => 1+P.tau e)]
    apply prod_congr rfl
    rintro ⟨v,j⟩ _
    by_cases h : v = G.r e <;> by_cases k : j = G.lift e p.2 <;> simp [pairFactor,hl,h,k]
  · simp [pairFactor,hl]

theorem prod_pairs (e : E) :
    (∏ p ∈ sites, ∏ q ∈ sites, G.pairFactor P.tau p q e) =
      ∏ i : I, if (G.l e,i) ∈ sites then
        if (G.r e,G.lift e i) ∈ sites then 1+P.tau e else 1 else 1 := by
  simp_rw [G.prod_target P sites e]
  exact slice_prod sites (G.l e) (fun i => if (G.r e,G.lift e i) ∈ sites then 1+P.tau e else 1)

end Cover
end
end NextMoment
