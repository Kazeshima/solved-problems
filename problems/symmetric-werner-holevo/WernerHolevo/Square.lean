import WernerHolevo.Triangle

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Loops.Square

abbrev X := Bool × Bool
abbrev Key := X ⊕ X

def Adj (a b : X) := a = b ∨ a.1 ≠ b.1

def pos : Key → X × X
  | .inl a => (a,a)
  | .inr (x,y) => ((false,x),(true,y))

def d := imSqrt 2 / 2

theorem abs_d : d * conj d = 1/2 := by
  simp only [d,map_div₀,map_ofNat,star_imSqrt]
  linear_combination -(imSqrt_sq 2)/4

theorem star_d : conj d = -d := by
  simp [d,map_ofNat,neg_div]

theorem d_ne : d ≠ 0 := by
  intro h
  have he := abs_d
  norm_num [h] at he

def M : Mat X := fun a b => if a=b then d else
  if a.1=b.1 then 0 else if a.2 ∧ b.2 then -1/2 else 1/2

theorem active (a b : X) : M a b ≠ 0 ↔ Adj a b := by
  by_cases h : a = b
  · rw [M, if_pos h]
    exact iff_of_true d_ne (Or.inl h)
  by_cases k : a.1 = b.1
  · simp [M,Adj,h,k]
  rw [M,if_neg h,if_neg k]
  exact iff_of_true (by split <;> norm_num) (Or.inr k)

theorem size (a b : X) (hab : M a b ≠ 0) :
    4 * (M a b * conj (M a b)) = 1 + pick (a = b) := by
  by_cases h : a = b
  · rw [M, if_pos h,abs_d,pick_yes h]
    norm_num
  have k := ((active _ _).mp hab).resolve_left h
  rw [M, if_neg h, if_neg k, pick_no h]
  split <;> norm_num [map_ofNat]

set_option maxHeartbeats 600000 in
theorem good : Good M := by
  constructor
  · intro a b
    simp only [M,eq_comm,and_comm]
  rintro ⟨x,i⟩ ⟨y,j⟩
  have hh : d*d = -(1/2) := by
    have := abs_d
    rw [star_d] at this
    linear_combination -this
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases x <;> cases y <;> cases i <;> cases j <;>
    simp +decide only [M,pick,↓reduceIte] <;> norm_num [map_ofNat,star_d,hh] <;>
    ring1

theorem hits (a b : X) (h : M a b ≠ 0) :
    ∃ k, Same a b (pos k).1 (pos k).2 := by
  rcases (active _ _).mp h with rfl|h'
  · exact ⟨.inl a,Or.inl ⟨rfl,rfl⟩⟩
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  cases x <;> cases y
  · exact (h' rfl).elim
  · exact ⟨.inr (i,j),Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inr (j,i),Or.inr ⟨rfl,rfl⟩⟩
  exact (h' rfl).elim

theorem gauge (m : X → Mark) : Gauge m 0 M pos where
  good := good
  enough _ _ _ := Nat.zero_le _
  size := size
  hits := hits

def marks (a b c d : Mark) : X → Mark
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

def m₁ := marks ⟨0,14⟩ ⟨3,8⟩ ⟨1,4⟩ ⟨5,4⟩
def m₂ := marks ⟨0,2⟩ ⟨6,6⟩ ⟨3,12⟩ ⟨7,4⟩
def m₃ := marks ⟨4,10⟩ ⟨6,2⟩ ⟨5,0⟩ ⟨7,0⟩

end Loops.Square

end WernerHolevo
