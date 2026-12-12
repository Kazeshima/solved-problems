import MirrorSchur.TraceFloor

/-! Order two. A one-sided inclusion, with the opposite endpoint undetermined. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
theorem second_inclusion (h : 2 ≤ n) :
    Set.Ioc (-(25/24)) 1 ⊆ realValues n 2 ∧ realValues n 2 ⊆ Set.Ioo (-(25/24)) (25/24) := by
  rw [← K_sq]
  constructor
  · intro x hx
    obtain ⟨a,ha,ha'⟩ := (sharp_negative le_rfl h).exists_between hx.1
    exact between ha (one_mem h) h ⟨ha'.2.le,hx.2⟩
  rintro x ⟨A,B,D,a,b,d,_,_,_,hp,rfl⟩
  change -K^2 < _ ∧ _ < K^2
  rw [← abs_lt, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  exact strict a.posSemidef b.posSemidef d.posSemidef (by decide) hp

end
end MirrorSchur
