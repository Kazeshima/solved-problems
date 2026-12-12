import Finch.Degree

namespace Finch

abbrev Point := ℤ × ℤ

def axes : Finset Point := {(1,0),(-1,0),(0,1),(0,-1)}

theorem axial {d : Point} : d ∈ axes ↔
    (d.1 = 1 ∨ d.1 = -1) ∧ d.2 = 0 ∨ d.1 = 0 ∧ (d.2 = 1 ∨ d.2 = -1) := by
  rcases d with ⟨x,y⟩
  simp [axes]
  omega

def square : Lattice Point where
  dirs := ↑axes
  finite := axes.finite_toSet
  neg := by
    intro d h
    change d ∈ axes at h
    exact axial.mpr (by simp only [Prod.fst_neg,Prod.snd_neg]; have := axial.mp h; omega)
  inject := by
    intro x y he
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    simp only [dbl, Prod.fst_add, Prod.snd_add] at ha hb
    ext <;> omega
  separate := by
    intro x y d e hd he h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    have hd' := axial.mp hd
    have he' := axial.mp he
    simp only [dbl, Prod.fst_add, Prod.snd_add] at ha hb
    rw [Prod.ext_iff,Prod.ext_iff]
    simp only [Prod.fst_neg,Prod.snd_neg]
    omega
  color x := decide ((x.1+x.2)%2 = 1)
  even x := by simp only [dbl,Prod.fst_add,Prod.snd_add,decide_eq_false_iff_not]; omega
  flip x d hd := by
    have h := axial.mp hd
    simp only [Prod.fst_add,Prod.snd_add]
    by_cases he : (x.1+x.2)%2 = 1
    · simp [he,show (x.1+d.1+(x.2+d.2))%2 ≠ 1 by omega]
    · simp [he,show (x.1+d.1+(x.2+d.2))%2 = 1 by omega]

theorem square_degree : square.dirs.ncard = 4 := by
  change (↑axes : Set Point).ncard = 4
  rw [Set.ncard_eq_toFinset_card _ axes.finite_toSet,
    show axes.finite_toSet.toFinset = axes by ext; simp]
  decide

/-- Ulam–Warburton starts with the origin active at stage one. -/
noncomputable def U := square.count

/-- The four von Neumann neighbors in ordinary coordinates. -/
def neighbor (x y : Point) :=
  (y.1 = x.1+1 ∨ y.1 = x.1-1) ∧ y.2 = x.2 ∨
    y.1 = x.1 ∧ (y.2 = x.2+1 ∨ y.2 = x.2-1)

theorem neighbor_iff {x y : Point} : neighbor x y ↔ y-x ∈ square.dirs := by
  change _ ↔ y-x ∈ axes
  rw [axial]
  simp only [neighbor,Prod.fst_sub,Prod.snd_sub]
  omega

theorem ulam_rule (n : ℕ) (x : Point) :
    x ∈ square.active (n+1) ↔ x ∈ square.active n ∨
      ∃! y, neighbor x y ∧ y ∈ square.active n := by
  rw [Lattice.active,Lattice.mem_step]
  apply or_congr_right
  constructor
  · rintro ⟨d,⟨hd,hx⟩,hu⟩
    refine ⟨x+d,⟨neighbor_iff.mpr (by simpa using hd),hx⟩,?_⟩
    rintro y ⟨hy,h⟩
    have hh := hu (y-x) ⟨neighbor_iff.mp hy,by simpa using h⟩
    rw [← hh]
    abel
  · rintro ⟨y,⟨hy,hx⟩,hu⟩
    refine ⟨y-x,⟨neighbor_iff.mp hy,by simpa using hx⟩,?_⟩
    rintro d ⟨hd,h⟩
    have hh := hu (x+d) ⟨neighbor_iff.mpr (by simpa using hd),h⟩
    rw [← hh]
    abel

end Finch
