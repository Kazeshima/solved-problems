import SparseWH.Road

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Zig

variable {r : ℕ}

theorem near_consecutive (i : Fin r) (b : Bool) {j : ℕ} (hj : j+1 < r-1) :
    Near (path i) (some (site i b j)) (some (site i b (j+1))) := by
  refine ⟨pos (j := j) (by omega) b,pos hj b,?_,path_pos _ _ _,path_pos _ _ _⟩
  cases b
  · left
    apply Fin.ext
    simp only [Ports.turn_val,pos,Length,Bool.false_eq_true,↓reduceIte]
    split <;> omega
  right
  apply Fin.ext
  simp only [Ports.turn_val,pos,Length,↓reduceIte]
  split <;> omega

theorem near_pole (hr : 2 ≤ r) (i : Fin r) (b : Bool) :
    Near (path i) none (some (site i b 0)) := by
  refine ⟨_,pos (j := 0) (by omega) b,?_,path_start _ hr,path_pos _ _ _⟩
  cases b
  · left
    apply Fin.ext
    simp only [Ports.turn_val,pos,Length,Bool.false_eq_true,↓reduceIte]
    split <;> omega
  right
  apply Fin.ext
  simp only [Ports.turn_val,pos,Length,↓reduceIte]
  split <;> omega

theorem near_bridge (hr : 2 ≤ r) (i : Fin r) (b : Bool) :
    Near (path i) (some (site i b (r-2))) (some (site i (!b) (r-2))) := by
  refine ⟨pos (j := r-2) (by omega) b,pos (j := r-2) (by omega) (!b),
    ?_,path_pos _ _ _,path_pos _ _ _⟩
  cases b
  · left
    apply Fin.ext
    simp only [Ports.turn_val,pos,Length,Bool.not_false,Bool.false_eq_true,↓reduceIte]
    split <;> omega
  right
  apply Fin.ext
  simp only [Ports.turn_val,pos,Length,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  split <;> omega

variable [NeZero (2*r)]

theorem move (x : Z r) (j : ℕ) : ∃ i b, x = site i b j := by
  obtain ⟨i,b,h⟩ := cover (x-q r j)
  exact ⟨i,b,sub_eq_iff_eq_add.mp h⟩

theorem pole (hr : 2 ≤ r) (x : Z r) : ∃ i, Near (path i) none (some x) := by
  obtain ⟨i,b,rfl⟩ := move x 0
  exact ⟨i,near_pole hr i b⟩

theorem bridge (hr : 2 ≤ r) (x : Z r) :
    ∃ i, Near (path i) (some x) (some (x+r)) := by
  obtain ⟨i,b,rfl⟩ := move x (r-2)
  have he : site i b (r-2) + r = site i (!b) (r-2) := by
    rw [site,site,point,point,← flip]
    abel
  exact ⟨i,by rw [he]; exact near_bridge hr i b⟩

theorem distance (x : Z r) (d : ℕ) (hl : 2 ≤ d) (hu : d < r) :
    ∃ i, Near (path i) (some x) (some (x+↑d)) := by
  let j := d-2
  have hd : j+2=d := by omega
  rcases jump r j with h|h
  · obtain ⟨i,b,rfl⟩ := move x j
    refine ⟨i,?_⟩
    have e : site i b j + ↑d = site i b (j+1) := by rw [site,site,h,hd,add_assoc]
    rw [e]
    exact near_consecutive i b (by omega)
  obtain ⟨i,b,rfl⟩ := move x (j+1)
  refine ⟨i,?_⟩
  have e : site i b (j+1) + ↑d = site i b j := by rw [site,site,h,hd,add_assoc]
  rw [e]
  exact (near_consecutive i b (by omega)).symm

end Zig

end SparseWH
