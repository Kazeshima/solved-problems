import Transversal.Certificates

/-!
The continuous families. With identical amplitudes on complementary words,
multiplying both by a unit phase constant on the connected components of the
distance graph preserves every relevant local matrix element.
-/

open scoped BigOperators ComplexConjugate
open Finset
noncomputable section

namespace Transversal

variable {n r : ℕ}

def Respects (X Y : Fin r → Word n) (ξ : Fin r → ℂ) : Prop :=
  ∀ i j, (changed (X i) (Y j)).card ≤ 2 → ξ i = ξ j

def Twist (X : Fin r → Word n) (ξ : Fin r → ℂ) : Prop :=
  (∀ i, conj (ξ i) * ξ i = 1) ∧ Respects X X ξ ∧ Respects X (flip ∘ X) ξ

private theorem twist_inner {X Y : Fin r → Word n} {ξ : Fin r → ℂ}
    (hu : ∀ i, conj (ξ i) * ξ i = 1) (h : Respects X Y ξ) (a : Fin r → ℂ) :
    innerC (expand X (ξ*a)) (expand Y (ξ*a)) = innerC (expand X a) (expand Y a) := by
  rw [innerC_expand,innerC_expand]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  by_cases he : X i = Y j
  · have hh := h i j (by simp [he,changed_self])
    simp only [if_pos he,Pi.mul_apply,map_mul,hh]
    rw [mul_mul_mul_comm,hu,one_mul]
  · simp [he]

private theorem twist_pair {X Y : Fin r → Word n} {ξ : Fin r → ℂ}
    (hu : ∀ i, conj (ξ i) * ξ i = 1) (h : Respects X Y ξ) (a : Fin r → ℂ)
    {E : Operator n} (he : Local E) :
    pairing (expand X (ξ*a)) E (expand Y (ξ*a)) = pairing (expand X a) E (expand Y a) := by
  rw [pairing_expand,pairing_expand]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  by_cases gap : (changed (X i) (Y j)).card ≤ 2
  · simp only [Pi.mul_apply,map_mul,h i j gap]
    rw [mul_assoc (conj (ξ j)),mul_mul_mul_comm,hu,one_mul]
  · simp [he.zero (by omega : 3 ≤ (changed (X i) (Y j)).card)]

theorem Twist.code {X : Fin r → Word n} {a ξ : Fin r → ℂ} (ht : Twist X ξ)
    (h : Code (expand X a) (expand (flip ∘ X) a)) :
    Code (expand X (ξ*a)) (expand (flip ∘ X) (ξ*a)) := by
  obtain ⟨hu,h1,h2⟩ := ht
  have h3 : Respects (flip ∘ X) (flip ∘ X) ξ := by
    intro i j hh
    exact h1 i j (by simpa only [Function.comp_apply,changed_flip] using hh)
  have h4 : Respects (flip ∘ X) X ξ := by
    intro i j hh
    apply h2
    simpa only [Function.comp_apply,changed_opposite] using hh
  refine ⟨(twist_inner hu h1 _).trans h.1,(twist_inner hu h3 _).trans h.2.1,
    (twist_inner hu h2 _).trans h.2.2.1,?_⟩
  intro E he
  rw [twist_pair hu h1 _ he,twist_pair hu h3 _ he,
      twist_pair hu h2 _ he,twist_pair hu h4 _ he]
  exact h.2.2.2 _ he

/-- Each componentwise twist of these particular sparse amplitudes gives
an exact detecting code with the specified projective logical order. -/
def Certificate.Family (c : Certificate) (n : ℕ) : Prop :=
  0 < c.modulus ∧ ∃ (z : Fin n → ℂ) (ζ : ℂ),
    (∀ i, ‖z i‖ = 1) ∧ IsPrimitiveRoot ζ c.modulus ∧
    ∀ ξ, Twist (c.words n) ξ →
      let a := ξ * (fun i => amp c.modulus (c.weight n i) (c.phase n i))
      let u := expand (c.words n) a
      let v := expand (flip ∘ c.words n) a
      Code u v ∧ (∀ x, prodPhase z x * u x = u x) ∧
        (∀ x, prodPhase z x * v x = ζ * v x)

theorem Valid.twists {c : Certificate} (h : c.Good n) : c.Family n := by
  let m := c.modulus
  let a := c.angle n
  let X := c.words n
  let ω := Complex.exp (2 * Real.pi * Complex.I / m)
  have hw : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m h.pos.ne'
  let z := fun j => ω ^ a j
  let ζ := ω ^ (∑ j, a j)
  have prod : ∀ x : Word n, prodPhase z x = ω ^ (∑ j, if x j then a j else 0) := by
    intro x
    rw [← Finset.prod_pow_eq_pow_sum]
    refine prod_congr rfl ?_
    intro j _
    cases x j <;> simp [z]
  have first : ∀ i, prodPhase z (X i) = 1 := by
    intro i
    rw [prod]
    exact (hw.pow_eq_one_iff_dvd _).mpr (h.same _)
  have second : ∀ i, prodPhase z ((flip ∘ X) i) = ζ := by
    intro i
    have split : (∑ j, if X i j then a j else 0) +
        (∑ j, if (flip (X i)) j then a j else 0) = ∑ j, a j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      cases hx : X i j <;> simp [flip,hx]
    have hh := first i
    rw [prod] at hh
    rw [Function.comp_apply, prod, show ζ = ω ^ (∑ j, a j) from rfl,← split,pow_add,hh,one_mul]
  refine ⟨h.pos,z,ζ,?_,hw.pow_of_coprime _ h.coprime,?_⟩
  · intro j
    simp [z,norm_pow,Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one h.pos.ne']
  intro ξ ht
  let b := ξ * (fun i => amp m (c.weight n i) (c.phase n i))
  refine ⟨ht.code h.code,?_,?_⟩
  · intro x
    simpa using phase_expand X b z 1 first x
  · exact phase_expand (flip ∘ X) b z ζ second

end Transversal
