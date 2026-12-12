import LocalConvex.Restart

/-! Initial and free boundary terms in the generating function. -/
namespace LocalConvex
noncomputable section
open Cap

def extra (k : ℕ) : ℝ := if k = 1 then 0 else 1

variable {k : ℕ} {q : ℝ}

theorem total_eq (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) :
    total k q = 1 + q * T k free (bound (k+1)) (bound (k+1)) q +
      extra k * q^2 * B k 2 q := by
  rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
  · rw [total,T_one hk hq h]
    simp [extra]
  · have h₁ := T_one hk hq h free (bound 3)
    have h₂ := T_delta hk hq h 0 free 3
    unfold B total
    simp only [extra,if_neg (by decide : (2:ℕ) ≠ 1)]
    linear_combination h₁ + h₂

theorem restart_eq (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) :
    (1-q) * (T k free free free q + q*B k 1 q + extra k*q^2*B k 2 q) = total k q := by
  have ha := T_step hk hq h free free (t:=free) trivial
  have hb := T_step hk hq h (bound k) free (t:=free) trivial
  have hc := T_second hk hq h free free (bound (k+1)) (bound (k+1)) trivial
  have hd := T_second hk hq h (bound k) free (bound (k+1)) (bound (k+1)) hk'
  have he := total_eq hk hk' hq h
  simp only [down,up] at ha hb
  unfold total B at *
  linear_combination (1-q)*ha + q*hb + q*(1-q)*(hc-hd) - (1-q)*he

theorem series_eq (hk : k ≤ 2) (hk' : 1 ≤ k) (hq : 0 ≤ q) (h : 2*q < 1) :
    (1-q) * (F k q - (1-q)) =
      2*q*(total k q - (1-q)*(q*B k 1 q + extra k*q^2*B k 2 q)) := by
  linear_combination (1-q)*(ordinary hk hq h) + 2*q*(restart_eq hk hk' hq h)

end
end LocalConvex
