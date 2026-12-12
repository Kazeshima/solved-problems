import Dyadic.Classification

/-! The parity class of a center specifies its possible birth time modulo four. -/

namespace Sieve

open Toothpick

def Phase (n x y : ℤ) :=
  x%2 = 0 ∧ y%2 = 0 ∧ n%4 = 1 ∨
  x%2 = 0 ∧ y%2 = 1 ∧ n%4 = 2 ∨
  x%2 = 1 ∧ y%2 = 1 ∧ n%4 = 3 ∨
  x%2 = 1 ∧ y%2 = 0 ∧ n%4 = 0

theorem birth_aux (m : ℕ) {x y : ℤ} (h : T (m+1) x y) (old : ¬T m x y) :
    Phase (m+1) x y := by
  induction m generalizing x y with
  | zero =>
    by_cases he : (x+y)%2 = 0
    · rw [t_vertical _ he] at h
      simp [T, Toothpick.One] at h
      unfold Phase
      omega
    · rw [t_horizontal _ (by omega)] at h
      simp [T, Toothpick.One] at h
  | succ m ih =>
    by_cases he : (x+y)%2 = 0
    · rw [t_vertical _ he] at h
      rcases h with prev | root | ⟨hl,hr⟩ | ⟨hr,hl⟩
      · exact (old prev).elim
      · rcases root with ⟨rfl,rfl⟩
        exact (old (seeded m)).elim
      · have hb := ih hl (by
          intro hg
          exact old ((t_vertical _ he).mpr (.inr (.inr (.inl ⟨hg, fun ht => hr (t_persist ht)⟩)))))
        unfold Phase at *
        omega
      · have hb := ih hr (by
          intro hg
          exact old ((t_vertical _ he).mpr (.inr (.inr (.inr ⟨hg, fun ht => hl (t_persist ht)⟩)))))
        unfold Phase at *
        omega
    · have ho : (x+y)%2 = 1 := by omega
      rw [t_horizontal _ ho] at h
      rcases h with prev | ⟨hl,hr⟩ | ⟨hr,hl⟩
      · exact (old prev).elim
      · have hb := ih hl (by
          intro hg
          exact old ((t_horizontal _ ho).mpr (.inr (.inl ⟨hg, fun ht => hr (t_persist ht)⟩))))
        unfold Phase at *
        omega
      · have hb := ih hr (by
          intro hg
          exact old ((t_horizontal _ ho).mpr (.inr (.inr ⟨hg, fun ht => hl (t_persist ht)⟩))))
        unfold Phase at *
        omega

variable {n x y : ℤ}

theorem birth (h : C n x y) (old : ¬C (n-1) x y) : Phase n x y := by
  have hn := bounds h
  unfold C at h old
  rw [show n.toNat = (n-1).toNat+1 by omega] at h
  have hb := birth_aux _ h old
  rwa [show (((n-1).toNat:ℤ)+1) = n by omega] at hb

theorem V_earlier (h : V n x y)
    (ht : n%2 = 0 ∨ n%4 = 3 ∧ x%2 = 0) : V (n-1) x y := by
  by_contra old
  unfold V at h old
  split at h <;> rename_i hh
  · rw [if_pos hh] at old
    have := birth h old
    unfold Phase at this
    omega
  · rw [if_neg hh] at old
    have := birth h old
    unfold Phase at this
    omega

theorem H_earlier (h : H n x y)
    (ht : n%2 = 1 ∨ n%4 = 0 ∧ y%2 = 1) : H (n-1) x y := by
  by_contra old
  unfold H at h old
  split at h <;> rename_i hh
  · rw [if_pos hh] at old
    have := birth h old
    unfold Phase at this
    omega
  · rw [if_neg hh] at old
    have := birth h old
    unfold Phase at this
    omega

end Sieve
