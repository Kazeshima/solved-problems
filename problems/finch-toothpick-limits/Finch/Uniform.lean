import Finch.Coupling
import Finch.Deficit
import Finch.PowerBound

namespace Finch

noncomputable section

variable {r n s t h : ℕ}

theorem pointwise (r n i t : ℕ) (hh : 0 < h) :
    shifted r n i ≤ A n + (tail A r t:ℝ) +
      tail A r h*(1+((i:ℝ)-t)^2/(h:ℝ)^2) := by
  have hn := standard.window (x := n) (r := r) (y := min (n+i) (2^r))
    (t := t+(i-t)) (min_le_right _ _) (by omega)
  have he := standard.tail_add r t (i-t)
  have hl : shifted r n i ≤ A n + (tail A r t:ℝ) + tail A r (i-t) := by
    unfold shifted
    exact_mod_cast (show A (min (n+i) (2^r)) ≤ A n + tail A r t + tail A r (i-t) by omega)
  exact hl.trans (add_le_add_left (standard.nearby _ _ _ hh) _)

/-- Uniform upper envelope from a binomial coupling. -/
theorem uniform_upper (hn : n ≤ 2^r) (t : ℕ) (hh : 0 < h) :
    (B n:ℝ) - A n ≤ tail A r t +
      tail A r h*(1+spread r t/(h:ℝ)^2) := by
  have he := (coupled hn).trans (avg_mono r (fun i => pointwise r n i t hh))
  rw [avg_error] at he
  linarith

theorem deficit_bound (hs : s ≤ r) (ht : t < 2^s) (hh : 0 < h) :
    (tail B r t:ℝ) ≤ tail A r h*(1+spread (r-s) t/(h:ℝ)^2) := by
  have he := deficit ht (r-s)
  rw [Nat.add_sub_of_le hs] at he
  have hh' : ∀ i : ℕ, (tail A r (t-i):ℝ) ≤ 0+
      tail A r h*(1+((i:ℝ)-t)^2/(h:ℝ)^2) := by
    intro i
    rw [zero_add,sub_sq_comm]
    exact standard.nearby _ _ _ hh
  have hu := he.trans (avg_mono _ hh')
  rwa [avg_error,zero_add] at hu

/-- At the matching position before the right endpoint, the deficit
from the envelope is controlled by a shorter binomial experiment. -/
theorem uniform_lower (hs : s ≤ r) (ht : t < 2^s) (hh : 0 < h) :
    (tail A r t:ℝ) - tail A r h*(1+spread (r-s) t/(h:ℝ)^2) ≤
      (B (2^r-t):ℝ) - A (2^r-t) := by
  have he := deficit_bound hs ht hh
  have ha := A_mono (Nat.sub_le (2^r) t)
  have hb := B_mono (Nat.sub_le (2^r) t)
  unfold tail at *
  rw [Nat.cast_sub hb,B_pow,A_pow] at he
  rw [Nat.cast_sub ha,A_pow]
  linarith

end
end Finch
