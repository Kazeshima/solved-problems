import ConvexPatterns.Small
import ConvexPatterns.Basis

/-! Convexity itself cannot be defined by avoiding consecutive patterns. -/
namespace ConvexPatterns
open LocalConvex List

variable {k m : ℕ}

def rising (k m : ℕ) := 0 :: 1 :: trail 2 (k+1) m

theorem rising_perm (k m : ℕ) : rising k m ~ range (k+1+2*(m+2)+2) := by
  rw [range_eq_range',range'_succ,range'_succ]
  exact .cons _ (.cons _ (trail_perm 2 (k+1) m))

theorem rising_bad (k m : ℕ) : ¬ Good k (rising k m) := by
  obtain ⟨x,y,h,_⟩ := trail_shape 2 (k+1) m 1 (by decide)
  obtain ⟨s,hs⟩ := h.left
  intro hg
  rw [rising,hs] at hg
  have := (good_cons.mp hg).1
  omega

theorem rising_occurs (k m : ℕ) : Consecutive (rising k m) (helper k m) := by
  let g : ℕ → ℕ := fun x => if x = 0 then 0 else x+1
  have hg : StrictMono g := by
    intro x y h
    unfold g
    split_ifs <;> omega
  have he : (trail 2 (k+1) m).map g = trail 3 (k+1) m := by
    rw [← trail_shift (c:=2)]
    apply map_congr_left
    intro x hx
    simp [g,show x ≠ 0 by have := mem_trail_lb hx; omega]
  exact ⟨g,[],[1],hg,by simp only [helper,rising,map_cons,he,nil_append]; rfl⟩

theorem no_consecutive_description (hk : k ≥ 1) (s : Set (List ℕ)) :
    ¬∀ n p, p ~ range n → (Good k p ↔ avoids s p) := by
  intro hs
  have ha := (hs _ _ (helper_perm k 0)).mp (helper_good hk 0).2
  exact rising_bad k 0 ((hs _ _ (rising_perm k 0)).mpr
    (fun q hq h => ha q hq (h.trans (rising_occurs k 0))))

end ConvexPatterns
