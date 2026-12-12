import MirrorSchur.Intermediate

/-! The exact interval of attainable ratios and density for integer data. -/

open Matrix Finset Polynomial Filter Topology
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {m n : ℕ}
theorem signed_range (hm : 3 ≤ m) (hn : m ≤ n) :
    realValues n m = Set.Ioo (-(K^m)) (K^m) := by
  ext x
  constructor
  · rintro ⟨A,B,D,a,b,d,_,_,_,hp,rfl⟩
    change -K^m < _ ∧ _ < K^m
    rw [← abs_lt, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    exact strict a.posSemidef b.posSemidef d.posSemidef (by omega) hp
  intro hx
  obtain ⟨a,ha,ha'⟩ := (sharp_negative (by omega) hn).exists_between hx.1
  obtain ⟨b,hb,hb'⟩ := (sharp hm hn).exists_between hx.2
  exact between ha hb hn ⟨ha'.2.le,hb'.1.le⟩

theorem closed_range (hm : 3 ≤ m) (hn : m ≤ n) :
    closure (values n m) = Set.Icc (-(K^m)) (K^m) := by
  refine Set.Subset.antisymm
    (closure_minimal (fun x hx => abs_le.mp (bounded hx)) isClosed_Icc) ?_
  have h : realValues n m ⊆ closure (values n m) := by
    rintro x ⟨A,B,D,a,b,d,i,j,l,hp,rfl⟩
    exact real_mem_closure a.posSemidef b.posSemidef d.posSemidef i j l hp
  rw [signed_range hm hn] at h
  have hp := pow_pos K_pos m
  rw [← closure_Ioo (neg_lt_self hp).ne]
  exact closure_minimal h isClosed_closure

end
end MirrorSchur
