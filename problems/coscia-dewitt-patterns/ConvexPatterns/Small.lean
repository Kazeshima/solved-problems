import ConvexPatterns.Interval
import ConvexPatterns.Endpoint

/-! Unbounded minimal forbidden patterns for k = 1, 2. -/
namespace ConvexPatterns
open LocalConvex List

variable {k n x : ℕ} {l : List ℕ}

def returnLow (k m : ℕ) := 1 :: 2 :: trail 3 (k+1) m ++ [0]

def helper (k m : ℕ) := 0 :: 2 :: trail 3 (k+1) m ++ [1]

theorem returnLow_perm (k m : ℕ) : returnLow k m ~ range (k+1+2*(m+2)+3) := by
  rw [range_eq_range',range'_succ,range'_succ,range'_succ]
  exact perm_append_comm.trans (.cons _ (.cons _ (.cons _ (trail_perm 3 (k+1) m))))

theorem helper_perm (k m : ℕ) : helper k m ~ range (k+1+2*(m+2)+3) := by
  rw [range_eq_range',range'_succ,range'_succ,range'_succ]
  exact perm_append_comm.trans ((Perm.swap _ _ _).trans
    (.cons _ (.cons _ (.cons _ (trail_perm 3 (k+1) m)))))

theorem helper_good (hk : k ≥ 1) (m : ℕ) :
    IsPerm k (k+1+2*(m+2)+3) (helper k m) := by
  obtain ⟨x,h⟩ := trail_snoc 3 (k+1) m k hk (a:=1) (by decide)
  exact ⟨helper_perm _ _,h.prepend_two (x:=0) (y:=2) (by omega) (by omega)⟩

theorem returnLow_forbidden (hk : k ≤ 2) (m : ℕ) :
    ¬Realized k (returnLow k m) := by
  apply flanked hk
  · obtain ⟨x,y,h,_⟩ := trail_shape 3 (k+1) m 1 (by decide)
    obtain ⟨s,hs⟩ := h.left
    exact ⟨_,by simp [returnLow,hs,show 3+(k+1)=k+4 by omega]; rfl⟩
  · exact ⟨1 :: 2 :: trail 4 k m,by simp [returnLow,trail_last]⟩

def squeeze (x : ℕ) := if x=1 then 0 else x

theorem squeeze_fix (h : ∀ x ∈ l, 2 ≤ x) : l.map squeeze = l := by
  apply Eq.trans _ (map_id l)
  apply map_congr_left
  intro x hx
  have := h x hx
  simp [squeeze,show x ≠ 1 by omega]

theorem returnLow_short_right (hk : k ≥ 1) (m : ℕ) :
    Fits k (1 :: 2 :: trail 3 (k+1) m) := by
  apply fits_by_map (q:=[1]) (n:=k+1+2*(m+2)+3) squeeze
  · rintro x hx y _ hxy
    have hx' : x ≠ 0 := by
      intro hz
      subst x
      have := mem_trail_lb (show 0 ∈ trail 3 (k+1) m by simpa using hx)
      omega
    unfold squeeze
    split_ifs <;> omega
  · rw [map_cons,map_cons,squeeze_fix (fun _ hx => le_trans (by decide) (mem_trail_lb hx))]
    exact helper_good hk m

theorem returnLow_short_left (hk : k ≥ 1) (m : ℕ) :
    Fits k (2 :: trail 3 (k+1) m ++ [0]) := by
  apply fits_drop (n:=k+1+2*(m+2)+2) 1 (by decide)
  · intro hm
    have := mem_trail_lb (show 1 ∈ trail 3 (k+1) m by simpa using hm)
    omega
  · simp only [map_append,map_cons,map_nil,lower_shift (c:=2) (k:=1) (by decide)]
    constructor
    · rw [range_eq_range',range'_succ,range'_succ]
      exact perm_append_comm.trans (.cons _ (.cons _ (trail_perm 2 (k+1) m)))
    · obtain ⟨x,h⟩ := trail_snoc 2 (k+1) m k hk (a:=0) (by decide)
      exact h.prepend (x:=1) (by omega)

theorem returnLow_minimal (hk : k ≥ 1) (hk' : k ≤ 2) (m : ℕ) :
    Minimal k (returnLow k m) := by
  exact minimal_of_ends (returnLow_forbidden hk' m) (a:=1) (b:=0) rfl rfl
    (returnLow_short_left hk m) (returnLow_short_right hk m)

end ConvexPatterns
