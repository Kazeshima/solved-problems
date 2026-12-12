import SparseWH.Base

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Qutrit

open Loops

abbrev X := Fin 3

def a : ℂ := (-1+imSqrt 15)/8
def b (t : Bool) := Ports.sign t * imSqrt 3 * a

theorem norm_a : a * conj a = 1/4 := by
  simp only [a,map_div₀,map_add,map_neg,map_one,map_ofNat,star_imSqrt]
  linear_combination -(imSqrt_sq 15)/64

theorem real_a : a + conj a = -1/4 := by
  simp only [a,map_div₀,map_add,map_neg,map_one,map_ofNat,star_imSqrt]
  ring

theorem norm_b (t) : b t * conj (b t) = 3/4 := by
  have he : Ports.sign t * conj (Ports.sign t) = 1 := Ports.sign_unit _
  rw [b,map_mul,mul_mul_mul_comm,norm_a,map_mul,mul_mul_mul_comm,he,one_mul,star_imSqrt]
  linear_combination -(imSqrt_sq 3)/4

theorem cross (t) : a * conj (b t) + b t * conj a = 0 := by
  cases t <;> simp [b,Ports.sign] <;> ring

def M (i : X) (t : Bool) : Mat X := fun x y =>
  if x=y then (if i=x then 1 else a) else (if i=x ∨ i=y then 0 else b t)

theorem symm (i t x y) : M i t x y = M i t y x := by
  by_cases h : x=y
  · subst y
    rfl
  simp [M,h,Ne.symm h,or_comm]

theorem third : ∀ i j : X, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide +kernel

theorem full : ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k → ∀ u, u=i ∨ u=j ∨ u=k := by
  decide +kernel

theorem sum3 (f : X → ℂ) {i j k : X} (h : i ≠ j) (g : i ≠ k) (p : j ≠ k) :
    ∑ u, f u = f i + f j + f k := by
  have hu : (univ : Finset X) = {k,j,i} := by
    ext x
    simp [or_comm,or_assoc,or_left_comm]
    exact full i j k h g p x
  rw [hu,sum_insert (by simp [Ne.symm p,Ne.symm g]),sum_insert (by simp [Ne.symm h]),sum_singleton]
  ring

theorem good (i t) : Good (M i t) where
  symm := symm i t
  gram := by
    intro x y
    by_cases h : x=y
    · subst y
      by_cases hx : i=x
      · subst x
        rw [sum_eq_single i]
        · simp [M]
        · intro j _ hj
          simp [M,Ne.symm hj]
        simp
      obtain ⟨j,hj,h'⟩ := third i x hx
      rw [sum3 _ hx hj h']
      norm_num [M,hx,Ne.symm hx,hj,h',norm_a,norm_b]
    rw [pick_no h]
    by_cases hx : i=x
    · subst i
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : x=j
      · subst j
        simp [M,Ne.symm h]
      simp [M,hj]
    by_cases hy : i=y
    · subst i
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : y=j
      · subst j
        simp [M,h]
      simp [M,hj]
    rw [sum3 _ hx hy h]
    simpa [M,hx,hy,h,Ne.symm hx,Ne.symm hy,Ne.symm h] using cross t

theorem sparse (i t) : Sparse 2 (M i t) := by
  intro x
  by_cases hx : i=x
  · subst x
    refine le_trans (sparse_single i ?_) (by decide)
    intro y hy
    simp [M,Ne.symm hy]
  obtain ⟨j,hj,h⟩ := third i x hx
  rw [width_card]
  refine le_trans (card_le_card (t := {x,j}) ?_) card_le_two
  intro k hk
  rcases full i x j hx hj h k with rfl|rfl|rfl
  · exact ((mem_filter.mp hk).2 (by simp [M,Ne.symm hx])).elim
  · simp
  simp

end Qutrit

end SparseWH
