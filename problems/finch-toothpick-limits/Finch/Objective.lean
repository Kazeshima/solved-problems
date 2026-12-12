import Finch.Greedy

namespace Finch

/-- With c=0 this minimizes 4 A. With c=1 it minimizes 3 U. -/
noncomputable def cost (c n : ℕ) := 4*A n-c

def Wins (c n m : ℕ) := cost c n*m^2 ≤ cost c m*n^2

def Winner (c r n : ℕ) := Cell r 1 n ∧ ∀ m : ℕ, Cell r 1 m → Wins c n m

variable {c r n m : ℕ}

theorem cost_pos (hc : c ≤ 1) (hn : 0 < n) :
    0 < cost c n ∧ cost c n + c = 4*A n := by
  have hh : A 1 ≤ A n := A_mono hn
  rw [A_one] at hh
  unfold cost
  omega

theorem cost_U (hn : 0 < n) : cost 1 n = 3*U n := by
  unfold cost
  rw [profile hn]
  omega

theorem cost_A (n : ℕ) : cost 0 n = 4*A n := by simp [cost]

theorem strict_support {x y : ℕ} (hx : 0 < x) (h : x*m^2 ≤ y*n^2) (hm : m ≠ n) :
    n*x+2*x*m < n*y+2*x*n := by
  have he : 2*m*n < m^2+n^2 := by
    rcases lt_or_gt_of_ne hm with hl | hr <;> nlinarith
  have hh := Nat.mul_lt_mul_of_pos_left he hx
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  nlinarith only [h,hh]

theorem Winner.support (hc : c ≤ 1) (h : Winner c r n) :
    Supported (cost c n) (2*n) r 1 n := by
  intro m hm hn
  obtain ⟨hp,he⟩ := cost_pos hc h.1.pos
  have hh := strict_support hp (h.2 m hm) hn
  have he' := (cost_pos hc hm.pos).2
  nlinarith only [hh,congrArg (n*·) he,congrArg (n*·) he']

end Finch
