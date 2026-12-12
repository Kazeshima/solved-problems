import NextMoment.Approach

/-! Optimal constants at fixed girth, first failed order and root mean. -/

namespace NextMoment
noncomputable section
namespace Shape
open Finset Cover
set_option linter.unusedSectionVars false
variable (s : Shape)

def Realizes (V E I : Type)
    [DecidableEq V] [DecidableEq E] [DecidableEq I] [Fintype V] [Fintype E] [Fintype I]
    (μ r : ℝ) :=
  ∃ (G : Cover V E I) (P : Parameters E),
    G.Conn univ univ ∧ G.GirthGE s.g ∧ ¬ G.GirthGE (s.g+1) ∧ G.First univ s.d ∧
    G.q P univ 1 = μ ∧
    (G.q P univ (s.d+1) - G.base.q P univ (s.d+1)) /
      (G.q P univ s.d - G.base.q P univ s.d) = r

def ratios (μ : ℝ) : Set ℝ :=
  {r | ∃ (V E I : Type) (dv : DecidableEq V) (de : DecidableEq E) (di : DecidableEq I)
       (fv : Fintype V) (fe : Fintype E) (fi : Fintype I),
       @Realizes s V E I dv de di fv fe fi μ r}

theorem strict_lower {μ r : ℝ} (h : r ∈ s.ratios μ) :
    (s.kappa:ℝ) * μ < r := by
  obtain ⟨V,E,I,dv,de,di,fv,fe,fi,G,P,_,hg,_,hf,rfl,rfl⟩ := h
  have hp := sub_pos.mpr (hf.strict P).1
  apply (lt_div_iff₀ hp).mpr
  by_cases he : s.g = s.d
  · rw [kappa,if_pos he,Nat.cast_ofNat]
    rw [he] at hg
    exact hf.twice P (hg.all P hf)
  · rw [kappa,if_neg he,Nat.cast_one,one_mul]
    exact hf.sharp P

theorem near_ratio {μ ε : ℝ} (h0 : 0 < μ) (h1 : μ < 1/2) (he : 0 < ε) :
    ∃ r ∈ s.ratios μ, r < s.kappa * μ + ε := by
  obtain ⟨P,hp,he⟩ := s.approach h0 h1 he
  refine ⟨s.delta P (s.d+1) / s.delta P s.d,?_,he⟩
  exact ⟨s.Node,s.Node,Bool,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,s.net,P,s.connected,s.girth,
    s.girth_exact,s.first,hp,rfl⟩

theorem infimum {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1/2) :
    IsGLB (s.ratios μ) (s.kappa * μ) ∧ s.kappa * μ ∉ s.ratios μ := by
  refine ⟨⟨fun _ h => (s.strict_lower h).le,?_⟩,fun h => (s.strict_lower h).false⟩
  intro z hz
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨r,hr,hlt⟩ := s.near_ratio h0 h1 he
  exact (hz hr).trans hlt.le

end Shape
end
end NextMoment
