import Finch.Candidates
import Finch.Cover
import Finch.Normalized
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

namespace Finch

noncomputable section

variable {c r n m : ℕ}

theorem wins_iff (c : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Wins c n m ↔ scaled (cost c) n ≤ scaled (cost c) m := by
  unfold Wins scaled
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem winner_exists (c r : ℕ) : ∃ n, Winner c r n := by
  have hh : (Finset.Ico (2^r) (2^(r+1)) : Finset ℕ).Nonempty :=
    Finset.nonempty_Ico.mpr (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))
  obtain ⟨n,hn,he⟩ := Finset.exists_min_image _ (scaled (cost c)) hh
  have h := cell_bounds.mpr (Finset.mem_Ico.mp hn)
  refine ⟨n,h,fun m hm => ?_⟩
  exact (wins_iff _ h.pos hm.pos).mpr (he _ (Finset.mem_Ico.mpr (cell_bounds.mp hm)))

theorem winner_iff (hc : c ≤ 1) :
    Winner c (r+1) n ↔ n ∈ candidates r ∧ ∀ m ∈ candidates r, Wins c n m := by
  constructor
  · intro hn
    exact ⟨hn.candidate hc,fun m hm => hn.2 m (candidates_cell hm)⟩
  · rintro ⟨hn,hw⟩
    obtain ⟨j,hj⟩ := winner_exists c (r+1)
    have hh := candidates_cell hn
    refine ⟨hh,fun m hm => ?_⟩
    rw [wins_iff c hh.pos hm.pos]
    exact ((wins_iff c hh.pos hj.1.pos).mp (hw j (hj.candidate hc))).trans
      ((wins_iff c hj.1.pos hm.pos).mp (hj.2 m hm))

end
end Finch
