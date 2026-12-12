import MirrorSchur.Ratios
import MirrorSchur.Reach
import MirrorSchur.FourLimit

/-! Optimal constants and positive definite integer counterexamples. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
theorem bounded {x : ℝ} (h : x ∈ values n m) : |x| ≤ K^m := by
  obtain ⟨A,B,D,a,b,d,_,_,_,hp,rfl⟩ := h
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact cubic a.posSemidef b.posSemidef d.posSemidef _

/-- Sharp upper value for the signed comparison in Edit 3. -/
theorem sharp (hm : 3 ≤ m) (hn : m ≤ n) : IsLUB (values n m) (K^m) := by
  refine ⟨fun x hx => (le_abs_self x).trans (bounded hx), ?_⟩
  intro u hu
  exact closure_minimal (t := Set.Iic u) (fun _ hx => hu hx) isClosed_Iic
    ((reach hm).mem_closure hn)

/-- The opposite endpoint, including orders two and four. -/
theorem sharp_negative (hm : 2 ≤ m) (hn : m ≤ n) :
    IsGLB (values n m) (-(K^m)) := by
  refine ⟨fun x hx => (abs_le.mp (bounded hx)).1, ?_⟩
  intro u hu
  have h : approaches m (-(K^m)) := by
    by_cases h2 : m = 2
    · subst m; exact Two.negative
    by_cases h4 : m = 4
    · subst m; exact Four.negative
    exact (both (by omega)).2
  exact closure_minimal (t := Set.Ici u) (fun _ hx => hu hx) isClosed_Ici
    (h.mem_closure hn)

theorem sharp_abs (hm : 2 ≤ m) (hn : m ≤ n) :
    IsLUB (abs '' (values n m)) (K^m) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact bounded hx
  intro u hu
  have h (x) (hx : x ∈ values n m) : |x| ≤ u := hu ⟨x,hx,rfl⟩
  by_cases hm' : 3 ≤ m
  · exact (sharp hm' hn).2 (fun x hx => (le_abs_self x).trans (h x hx))
  have g : -u ≤ -(K^m) := (sharp_negative hm hn).2
    (fun x hx => (abs_le.mp (h x hx)).1)
  exact neg_le_neg_iff.mp g

theorem counterexample (hm : 3 ≤ m) (hn : m ≤ n) :
    ∃ A B D : Mat (Fin n), A.PosDef ∧ B.PosDef ∧ D.PosDef ∧
      integral A ∧ integral B ∧ integral D ∧ e (L A B D) m < e (R A B D) m := by
  have hk : 1 < K := by nlinarith [K_sq, K_pos]
  have h : 1 < K^m := one_lt_pow₀ hk (by omega)
  obtain ⟨x,hx,hx'⟩ := (sharp hm hn).exists_between h
  obtain ⟨A,B,D,a,b,d,ia,ib,id,hp,rfl⟩ := hx
  refine ⟨A,B,D,a,b,d,ia,ib,id,?_⟩
  simpa only [one_mul] using (lt_div_iff₀ hp).mp hx'.1

end
end MirrorSchur
