import WernerHolevo.Rainbow
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

/-- The arithmetic group used to name the ordinary colors. -/
abbrev Z (t : ℕ) := ZMod (2*t+3)

variable {t : ℕ}

theorem cardZ (t : ℕ) : Fintype.card (Z t) = 2*t+3 := ZMod.card _

def half (t : ℕ) : Z t := ↑(t+2)

theorem twice (t : ℕ) : half t + half t = 1 := by
  unfold half
  rw [← Nat.cast_add,show t+2+(t+2)=2*t+3+1 by omega,Nat.cast_add,ZMod.natCast_self]
  simp

theorem halved (x : Z t) : half t * x + half t * x = x := by
  rw [← add_mul,twice,one_mul]

theorem fixed {x y : Z t} (h : x+x = y+y) : x = y := by
  apply_fun (half t * ·) at h
  simpa only [mul_add,halved] using h

theorem debias (x i : Z t) : x = i + ↑(x-i).val := by
  rw [ZMod.natCast_zmod_val]
  ring

structure Pairing (t : ℕ) where
  center : Z t
  a : Z t
  b : Z t
  first : Fin t → Z t
  second : Fin t → Z t
  sum : a+b = center+center
  sums : ∀ d, first d + second d = center+center
  hits : ∀ x : Z t, x = center ∨ x = a ∨ x = b ∨
    ∃ d, x = first d ∨ x = second d

theorem Pairing.fibres (P : Pairing t) {x y : Z t} (h : x+y = P.center+P.center)
    (hne : x ≠ y) : Same x y P.a P.b ∨ ∃ d, Same x y (P.first d) (P.second d) := by
  rcases P.hits x with hx|hx|hx|⟨d,hx|hx⟩
  · subst x
    exact (hne (add_left_cancel h).symm).elim
  · subst x
    exact Or.inl (Or.inl ⟨rfl,add_left_cancel (h.trans P.sum.symm)⟩)
  · subst x
    exact Or.inl (Or.inr ⟨rfl,add_left_cancel (h.trans (P.sum.symm.trans (add_comm _ _)))⟩)
  · subst x
    exact Or.inr ⟨d,Or.inl ⟨rfl,add_left_cancel (h.trans (P.sums d).symm)⟩⟩
  subst x
  exact Or.inr ⟨d,Or.inr ⟨rfl,add_left_cancel (h.trans ((P.sums d).symm.trans (add_comm _ _)))⟩⟩

def rowOdd (i : Z t) : Pairing t where
  center := i
  a := i-1
  b := i+1
  first d := i-↑(d.val+2)
  second d := i+↑(d.val+2)
  sum := by ring
  sums _ := by ring
  hits x := by
    let j := (x-i).val
    have hj : j < 2*t+3 := ZMod.val_lt _
    have h : x = i + ↑j := debias x i
    by_cases h0 : j = 0
    · exact Or.inl (by simpa [h0] using h)
    by_cases h1 : j = 1
    · exact Or.inr (Or.inr (Or.inl (by simpa [h1] using h)))
    have hn : x = i - ↑(2*t+3-j) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub,sub_neg_eq_add]
      exact h
    by_cases he : j = 2*t+2
    · exact Or.inr (Or.inl (by simpa [show 2*t+3-j=1 by omega] using hn))
    refine Or.inr (Or.inr (Or.inr ?_))
    by_cases hk : j ≤ t+1
    · refine ⟨⟨j-2,by omega⟩,Or.inr ?_⟩
      change x = i + ↑(j-2+2)
      rwa [show j-2+2=j by omega]
    refine ⟨⟨2*t+3-j-2,by omega⟩,Or.inl ?_⟩
    change x = i - ↑(2*t+3-j-2+2)
    rwa [show 2*t+3-j-2+2=2*t+3-j by omega]

def rowEven (i : Z t) : Pairing t where
  center := i+half t
  a := i
  b := i+1
  first d := i-↑(d.val+1)
  second d := i+↑(d.val+2)
  sum := by rw [add_add_add_comm,twice]; ring
  sums d := by rw [add_add_add_comm i (half t),twice]; push_cast; ring
  hits x := by
    let j := (x-i).val
    have hj : j < 2*t+3 := ZMod.val_lt _
    have h : x = i + ↑j := debias x i
    by_cases h0 : j = 0
    · exact Or.inr (Or.inl (by simpa [h0] using h))
    by_cases h1 : j = 1
    · exact Or.inr (Or.inr (Or.inl (by simpa [h1] using h)))
    by_cases he : j = t+2
    · exact Or.inl (by simpa only [he,half] using h)
    refine Or.inr (Or.inr (Or.inr ?_))
    by_cases hk : j ≤ t+1
    · refine ⟨⟨j-2,by omega⟩,Or.inr ?_⟩
      change x = i + ↑(j-2+2)
      rwa [show j-2+2=j by omega]
    refine ⟨⟨2*t+3-j-1,by omega⟩,Or.inl ?_⟩
    change x = i - ↑(2*t+3-j-1+1)
    rw [show 2*t+3-j-1+1=2*t+3-j by omega,Nat.cast_sub (by omega),
      ZMod.natCast_self,zero_sub,sub_neg_eq_add]
    exact h

end Rounds

end WernerHolevo
