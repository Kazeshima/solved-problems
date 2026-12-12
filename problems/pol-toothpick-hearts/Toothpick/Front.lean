import Toothpick.Ordinary

/-! A speed bound and the exact passage times along the two central diagonals. -/

namespace Toothpick

def Within (n : ℕ) (x y : ℤ) : Prop :=
  if (x+y)%2 = 0 then
    2*x+1 ≤ n ∧ 1-2*x ≤ n ∧ 2*y+1 ≤ n ∧ 1-2*y ≤ n
  else
    2*x+2 ≤ n ∧ 2-2*x ≤ n ∧ 2*y ≤ n ∧ -2*y ≤ n

theorem speed {n : ℕ} {x y : ℤ} (h : T n x y) : Within n x y := by
  induction n generalizing x y with
  | zero => cases h
  | succ n ih =>
    by_cases he : (x+y)%2 = 0
    · rw [t_vertical _ he] at h
      rw [Within, if_pos he]
      rcases h with old | root | ⟨hl, _⟩ | ⟨hr, _⟩
      · have hb := ih old
        rw [Within, if_pos he] at hb
        omega
      · omega
      · have hb := ih hl
        rw [Within, if_neg (by omega)] at hb
        omega
      · have hb := ih hr
        rw [Within, if_neg (by omega)] at hb
        omega
    · rw [t_horizontal _ (by omega)] at h
      rw [Within, if_neg he]
      rcases h with old | ⟨hd, _⟩ | ⟨hu, _⟩
      · have hb := ih old
        rw [Within, if_neg he] at hb
        omega
      · have hb := ih hd
        rw [Within, if_pos (by omega)] at hb
        omega
      · have hb := ih hu
        rw [Within, if_pos (by omega)] at hb
        omega

theorem corner_path (n : ℕ) :
    (∀ i : ℤ, 0 ≤ i → 2*i+1 ≤ n → T n i i) ∧
    (∀ i : ℤ, 0 < i → 2*i ≤ n → T n (i-1) i) := by
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    constructor
    · intro i hi h
      by_cases hp : 2*i+1 ≤ n
      · exact t_persist (ih.1 i hi hp)
      rw [t_vertical n (by omega)]
      by_cases hz : i = 0
      · exact .inr (.inl ⟨hz, hz⟩)
      refine .inr (.inr (.inl ⟨ih.2 i (by omega) (by omega), ?_⟩))
      intro hf
      have hb := speed hf
      rw [Within, if_neg (by omega)] at hb
      omega
    · intro i hi h
      by_cases hp : 2*i ≤ n
      · exact t_persist (ih.2 i hi hp)
      rw [t_horizontal n (by omega)]
      refine .inr (.inl ⟨ih.1 (i-1) (by omega) (by omega), ?_⟩)
      intro hf
      have hb := speed hf
      rw [Within, if_pos (by omega)] at hb
      omega

theorem diag (n : ℕ) (i : ℤ) : T n i i ↔ 2*i+1 ≤ n ∧ 1-2*i ≤ n := by
  constructor
  · intro h
    have hb := speed h
    rw [Within, if_pos (by omega)] at hb
    omega
  · intro h
    by_cases hi : 0 ≤ i
    · exact (corner_path n).1 i hi h.1
    · exact (t_neg n i i).mp ((corner_path n).1 (-i) (by omega) (by omega))

theorem diag_left (n : ℕ) {i : ℤ} (hi : 0 < i) : T n (i-1) i ↔ 2*i ≤ n := by
  constructor
  · intro h
    have hb := speed h
    rw [Within, if_neg (by omega)] at hb
    omega
  · exact (corner_path n).2 i hi

theorem diag_right (n : ℕ) {i : ℤ} (hi : i < 0) : T n (i+1) i ↔ -2*i ≤ n := by
  rw [← t_neg n, show -(i+1) = -i-1 by omega, diag_left n (by omega)]
  omega

end Toothpick
