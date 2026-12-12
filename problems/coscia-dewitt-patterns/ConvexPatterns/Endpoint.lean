import ConvexPatterns.Peak
import ConvexPatterns.Minimal

/-! Relabeling the two end-deletions of the proposed obstructions. -/
namespace ConvexPatterns
open LocalConvex List

variable {c d k n m x : ℕ} {p q : List ℕ}

theorem mem_trail_lb (h : x ∈ trail c d m) : c ≤ x := by
  obtain ⟨i,hi,he⟩ := mem_range'.mp ((trail_perm c d m).mem_iff.mp h)
  omega

def lower (c x : ℕ) := if x < c then x else x-1

theorem lower_mono {y : ℕ} (hc : 0 < c) (hy : y ≠ c) (h : x < y) : lower c x < lower c y := by
  unfold lower
  by_cases hx : x < c
  · rw [if_pos hx]
    split <;> omega
  · rw [if_neg hx,if_neg (show ¬y<c by omega)]
    omega

theorem lower_shift (hc : k ≤ c+1) : (trail (c+1) d m).map (lower k) = trail c d m := by
  rw [← trail_shift,map_map]
  apply Eq.trans _ (map_id _)
  apply map_congr_left
  intro x hx
  have := mem_trail_lb hx
  simp [Function.comp_def,lower,show ¬x+1 < k by omega]

theorem fits_by_map (g : ℕ → ℕ)
    (hg : ∀ x ∈ p, ∀ y ∈ p, x < y → g x < g y) (h : IsPerm k n (p.map g ++ q)) :
    Fits k p := ⟨g,n,[],q,hg,h⟩

theorem fits_drop (c : ℕ) (hc : 0 < c) (h : c ∉ p)
    (hh : IsPerm k n (p.map (lower c))) : Fits k p := by
  apply fits_by_map (q:=[]) (n:=n) (lower c)
  · rintro x _ y hy hxy
    exact lower_mono hc (by rintro rfl; contradiction) hxy
  · simpa using hh

end ConvexPatterns
