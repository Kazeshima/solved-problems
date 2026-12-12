import FiniteCoupling.Algebra

/-! Characterization of an even, Hermitian, particle–hole invariant operator
by its double creation derivatives, up to a scalar. -/

noncomputable section
namespace FiniteCoupling.Clifford
open Module LinearMap

variable {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] (F : Clifford V I)

def second (T : Op V) (i j : I) := ac (br T (F.c i)) (F.c j)

def mixed (T : Op V) (i j : I) := ac (br T (F.c i)) (F.f j)

structure Rigid (T : Op V) : Prop where
  self : star T = T
  even : br T F.parity = 0
  invariant : F.flip T = T
  flat : ∀ i j, F.second T i j = 0

theorem flip_mixed {T : Op V} (ht : F.flip T = T) (i j : I) :
    F.flip (F.mixed T i j) = -F.mixed T j i := by
  obtain ⟨s,hs⟩ := F.fc i j
  have he := ac_br T (F.f i) (F.c j)
  rw [hs,br_scalar] at he
  have h₁ : ∀ a b, F.flip (ac a b) = ac (F.flip a) (F.flip b) := by
    intro a b
    simp [ac]
  have h₂ : ∀ a b, F.flip (br a b) = br (F.flip a) (F.flip b) := by
    intro a b
    simp [br]
  rw [mixed,h₁,h₂,ht,F.flip_c,F.flip_f,br_scalar_right,ac_scalar_left,ac_scalar_right,
    smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact eq_neg_iff_add_eq_zero.mpr he

theorem star_mixed {T : Op V} (ht : star T = T) (i j : I) :
    star (F.mixed T i j) = F.mixed T j i := by
  obtain ⟨s,hs⟩ := F.cf j i
  have he := ac_br T (F.c j) (F.f i)
  rw [hs,br_scalar] at he
  rw [mixed,star_ac,star_br,ht,c,star_star,ac_neg]
  exact (eq_neg_iff_add_eq_zero.mpr he).symm

theorem mixed_commutes {T : Op V} (ht : F.Rigid T) (i j k : I) :
    br (F.mixed T i j) (F.c k) = 0 := by
  obtain ⟨s,hs⟩ := F.fc j k
  rw [mixed,br_ac,hs,br_scalar,show ac (br T (F.c i)) (F.c k) = 0 from ht.flat i k,
    br_zero,add_zero]

theorem mixed_zero {T : Op V} (ht : F.Rigid T) (i j : I) :
    F.mixed T i j = 0 := by
  have hf (k : I) : br (F.mixed T i j) (F.f k) = 0 := by
    have e := congrArg star (F.mixed_commutes ht j i k)
    rw [star_br,F.star_mixed ht.self,c,star_star,star_zero,neg_eq_zero] at e
    exact e
  obtain ⟨t,he⟩ := F.scalar (F.mixed T i j) hf (F.mixed_commutes ht i j)
  have heq : F.flip (F.mixed T i j) = star (F.mixed T i j) := by
    rw [he,F.flip_scalar,map_one,star_smul,star_one]
  rw [F.flip_mixed ht.invariant,F.star_mixed ht.self] at heq
  have hz : F.mixed T j i = 0 := by
    have h : (2:ℂ) • F.mixed T j i = 0 := by
      rw [two_smul,← sub_neg_eq_add,heq,sub_self]
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact star_eq_zero.mp ((F.star_mixed ht.self i j).trans hz)

theorem odd_central {D : Op V} (hf : ∀ i, ac D (F.f i) = 0)
    (hc : ∀ i, ac D (F.c i) = 0) (ho : ac D F.parity = 0) : D = 0 := by
  have h₁ (i : I) : br (D*F.parity) (F.f i) = 0 := by
    rw [br_mul_odd,hf,F.parity_odd,mul_zero,zero_mul,sub_zero]
  have h₂ (i : I) : br (D*F.parity) (F.c i) = 0 := by
    rw [br_mul_odd,hc,F.parity_c,mul_zero,zero_mul,sub_zero]
  obtain ⟨s,hs⟩ := F.scalar _ h₁ h₂
  have he : D = s • F.parity := by
    calc D = D*F.parity*F.parity := by rw [mul_assoc,F.parity_sq,mul_one]
         _ = s • F.parity := by rw [hs,smul_mul_assoc,one_mul]
  have hb : br D F.parity = 0 := by
    rw [he,br,smul_mul_assoc,mul_smul_comm,sub_self]
  have hn : D*F.parity = 0 := by
    have h : (2:ℂ) • (D*F.parity) = 0 := by
      rw [two_smul]
      unfold ac at ho
      rw [← (br_zero_iff _ _).mp hb] at ho
      exact ho
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  calc D = D*F.parity*F.parity := by rw [mul_assoc,F.parity_sq,mul_one]
       _ = 0 := by rw [hn,zero_mul]

theorem rigid_scalar {T : Op V} (ht : F.Rigid T) :
    ∃ t : ℝ, T = (t:ℂ) • (1 : Op V) := by
  have hc (i : I) : br T (F.c i) = 0 := by
    apply F.odd_central (F.mixed_zero ht i) (ht.flat i)
    have h := ac_br T (F.c i) F.parity
    rw [ht.even,ac_swap (F.c i) F.parity,F.parity_c,br_zero] at h
    simpa [ac] using h
  have hf (i : I) : br T (F.f i) = 0 := by
    have h := congrArg star (hc i)
    rw [star_br,ht.self,c,star_star,star_zero,neg_eq_zero] at h
    exact h
  obtain ⟨s,hs⟩ := F.scalar T hf hc
  have he := ht.self
  rw [hs,star_smul,star_one] at he
  have ha : (s.re:ℂ) + (s.re:ℂ) = star s + s := by
    apply Complex.ext <;> simp
  refine ⟨s.re,?_⟩
  apply_fun (fun a : Op V => (2:ℂ) • a) using
    (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0))
  change (2:ℂ) • T = (2:ℂ) • _
  rw [two_smul,two_smul,← add_smul,ha,add_smul,he,hs]

end FiniteCoupling.Clifford
