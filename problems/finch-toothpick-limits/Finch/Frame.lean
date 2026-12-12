import Finch.Universal
import Mathlib.Data.Set.Finite.Range

namespace Finch

/-- Distinct odd binary support vectors in a free abelian group. -/
structure Frame (ι J : Type) [Fintype ι] where
  vector : J → ι → ℤ
  binary : ∀ j i, vector j i = 0 ∨ vector j i = 1
  inject : Function.Injective vector
  odd : ∀ j, (∑ i, vector j i) % 2 = 1

namespace Frame

variable {ι J : Type} [Fintype ι] (F : Frame ι J)

def signed (p : J × Bool) : ι → ℤ :=
  if p.2 then F.vector p.1 else -(F.vector p.1)

theorem signed_odd (p : J × Bool) : (∑ i, F.signed p i) % 2 = 1 := by
  rcases p with ⟨j,b⟩
  have hh := F.odd j
  cases b <;> simp [signed,Finset.sum_neg_distrib] <;> omega

theorem distinct {j k : J} {a b : Bool} {x y : ι → ℤ}
    (he : dbl x+F.signed (j,a) = dbl y+F.signed (k,b)) : j = k := by
  apply F.inject
  funext i
  have h := congrFun he i
  have h₁ := F.binary j i
  have h₂ := F.binary k i
  cases a <;> cases b <;> simp [dbl,signed] at h <;> omega

theorem signed_inject : Function.Injective F.signed := by
  rintro ⟨j,a⟩ ⟨k,b⟩ he
  have hh := F.distinct (x := 0) (y := 0) (congrArg (dbl 0+·) he)
  subst k
  have ho := F.odd j
  have hs := congrArg (fun v : ι → ℤ => ∑ i, v i) he
  cases a <;> cases b <;> simp [signed,Finset.sum_neg_distrib] at hs ⊢ <;> omega

variable [Fintype J]

def lattice : Lattice (ι → ℤ) where
  dirs := Set.range F.signed
  finite := Set.finite_range _
  neg := by
    rintro _ ⟨⟨j,b⟩,rfl⟩
    exact ⟨(j,!b),by cases b <;> simp [signed]⟩
  inject := by
    intro x y he
    funext i
    have hh := congrFun he i
    simp [dbl] at hh
    omega
  separate := by
    rintro x y _ _ ⟨⟨j,a⟩,rfl⟩ ⟨⟨k,b⟩,rfl⟩ he
    have hh := F.distinct he
    subst k
    cases a <;> cases b <;> simp [signed]
  color x := decide ((∑ i, x i) % 2 = 1)
  even x := by simp [dbl,Finset.sum_add_distrib]; omega
  flip := by
    rintro x _ ⟨p,rfl⟩
    have ho := F.signed_odd p
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    by_cases h : (∑ i, x i) % 2 = 1
    · simp [h,show ((∑ i, x i)+(∑ i, F.signed p i))%2 ≠ 1 by omega]
    · simp [h,show ((∑ i, x i)+(∑ i, F.signed p i))%2 = 1 by omega]

theorem degree : F.lattice.dirs.ncard = 2*Fintype.card J := by
  change (Set.range F.signed).ncard = _
  rw [←Set.image_univ,Set.ncard_image_of_injective _ F.signed_inject,
      Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod]
  simp [mul_comm]

end Frame

end Finch
