import WernerHolevo.RawSystem
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Small

abbrev D (r : ℕ) := ZMod (n r)
abbrev Half (r : ℕ) := Fin (m r)

variable {r : ℕ}

theorem order : Fintype.card (D r) = n r := ZMod.card _

theorem digit_bound (r k : ℕ) : digit r k < m r := by
  have hn : 0 < n r := Nat.succ_pos _
  have ht := Nat.mod_lt k hn
  simp only [digit,m,n] at *
  omega

def radius (d : D r) : Half r := ⟨digit r d.val,digit_bound _ _⟩

theorem radius_val (d : D r) : (radius d).val = min d.val (n r - d.val) := by
  simp only [radius,digit,Nat.mod_eq_of_lt (ZMod.val_lt d)]

theorem radius_pos (d : Half r) : radius (d.val : D r) = d := by
  have hd : d.val < n r := by have := d.isLt; unfold n m at *; omega
  apply Fin.ext
  rw [radius_val,ZMod.val_natCast_of_lt hd]
  have := d.isLt
  unfold m n at *
  omega

theorem radius_neg (d : D r) : radius (-d) = radius d := by
  by_cases hd : d=0
  · rw [hd,neg_zero]
  letI : NeZero d := ⟨hd⟩
  apply Fin.ext
  rw [radius_val,radius_val,ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt d
  omega

theorem sign (d : D r) : ((radius d).val : D r) = d ∨ ((radius d).val : D r) = -d := by
  rw [radius_val]
  rcases min_choice d.val (n r - d.val) with h|h
  · exact Or.inl (by rw [h,ZMod.natCast_zmod_val])
  exact Or.inr (by rw [h,Nat.cast_sub (ZMod.val_lt d).le,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_sub])

theorem square_radius (d : D r) : ((radius d).val : D r)^2 = d^2 := by
  rcases sign d with h|h <;> simp [h]

theorem radius_zero (d : D r) : (radius d).val = 0 ↔ d=0 := by
  constructor
  · intro h
    rcases sign d with hs|hs <;> simpa [h,eq_comm] using hs
  intro hd
  rw [hd,radius_val]
  simp

theorem radius_cast (r j : ℕ) : (radius (j : D r)).val = digit r j := by
  rw [radius_val,ZMod.val_natCast]
  rfl

theorem corresponding (a b : D r) : radius a = radius b ↔ a=b ∨ a= -b := by
  constructor
  · intro h
    have hu := sign a
    rw [h] at hu
    rcases hu with hu|hu <;> rcases sign b with hv|hv
    · exact Or.inl (hu.symm.trans hv)
    · exact Or.inr (hu.symm.trans hv)
    · exact Or.inr (neg_eq_iff_eq_neg.mp (hu.symm.trans hv))
    exact Or.inl (neg_injective (hu.symm.trans hv))
  rintro (rfl|rfl)
  · rfl
  exact radius_neg _

def signed (r : ℕ) : Half r ⊕ Fin r → D r
  | .inl j => ↑j.val
  | .inr j => -↑(j.val+1)

theorem signed_bij (r : ℕ) : Function.Bijective (signed r) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro d
    rcases sign d with e|e
    · exact ⟨.inl (radius d),e⟩
    by_cases h : d=0
    · exact ⟨.inl (radius d),by simpa [h] using e⟩
    have hi : (radius d).val ≠ 0 := mt (radius_zero d).mp h
    have hj : (radius d).val < r+1 := (radius d).isLt
    refine ⟨.inr ⟨(radius d).val-1,by omega⟩,?_⟩
    change -↑((radius d).val-1+1) = d
    rw [Nat.sub_add_cancel (by omega),e,neg_neg]
  simp [order,Half,m,n]
  omega

theorem sum_radius (f : Half r → ℂ) :
    ∑ d : D r, f (radius d) = ∑ j : Half r, (if j.val=0 then (1:ℂ) else 2) * f j := by
  let e := Equiv.ofBijective (signed r) (signed_bij r)
  rw [← e.sum_comp (fun d => f (radius d)), Fintype.sum_sum_type]
  have hl (j : Half r) : radius (e (.inl j)) = j := radius_pos j
  have hr (j : Fin r) : radius (e (.inr j)) = j.succ := by
    change radius (-↑(j.val+1) : D r) = _
    rw [radius_neg]
    exact radius_pos j.succ
  simp_rw [hl,hr]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j : Fin (r+1) =>
    (if j.val=0 then (1:ℂ) else 2) * f j)]
  simp [← mul_sum]
  ring

end Small

end WernerHolevo
