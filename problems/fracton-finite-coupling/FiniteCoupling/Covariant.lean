import FiniteCoupling.Edges

/-! A charged quadratic operator is determined by its derivatives.
Horizontal translation rules out the scalar ambiguity for a nonzero
horizontal frequency. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

variable {V I J K : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

namespace Clifford
variable (F : Clifford V K)

/-- Unlike rigid_scalar, this uses annihilator commutation instead of
Hermiticity and particle–hole symmetry. -/
theorem analytic_scalar {T : Op V} (he : br T F.parity = 0)
    (hf : ∀ i, br T (F.f i) = 0) (hs : ∀ i j, F.second T i j = 0) :
    ∃ t : ℂ, T = t • 1 := by
  apply F.scalar T hf
  intro i
  refine F.odd_central ?_ (hs i) ?_
  · intro j
    obtain ⟨s,h⟩ := F.cf i j
    have e := ac_br T (F.c i) (F.f j)
    rw [hf,h,br_scalar] at e
    simpa [ac] using e
  · have h := ac_br T (F.c i) F.parity
    rw [he,ac_swap (F.c i) F.parity,F.parity_c,br_zero] at h
    simpa [ac] using h

/-- A nontrivial translation eigenvalue forces a scalar operator to vanish. -/
theorem charged_match {A B : Op V}
    (ea : br A F.parity = 0) (eb : br B F.parity = 0)
    (ha : ∀ i, br A (F.f i) = 0) (hb : ∀ i, br B (F.f i) = 0)
    (hs : ∀ i j, F.second A i j = F.second B i j)
    (T : Op V →ₗ[ℂ] Op V) (ht : T 1 = 1) {ζ : ℂ} (hl : ζ ≠ 1)
    (ta : T A = ζ • A) (tb : T B = ζ • B) : A = B := by
  have hd (x) (h : br A x = 0) (h' : br B x = 0) : br (A-B) x = 0 := by
    rw [br_zero_iff,sub_mul,mul_sub,(br_zero_iff _ _).mp h,(br_zero_iff _ _).mp h']
  have eq : ∀ i j, F.second (A-B) i j = 0 := by
    intro i j
    have h₁ (x y z : Op V) : br (x-y) z = br x z - br y z := by unfold br; noncomm_ring
    have h₂ (x y z : Op V) : ac (x-y) z = ac x z - ac y z := by unfold ac; noncomm_ring
    rw [second,h₁,h₂,sub_eq_zero]
    exact hs i j
  obtain ⟨s,hs⟩ := F.analytic_scalar (hd _ ea eb) (fun i => hd _ (ha i) (hb i)) eq
  have hz : T (A-B) = A-B := by rw [hs,map_smul,ht]
  rw [map_sub,ta,tb,← smul_sub] at hz
  have h : (ζ-1) • (A-B) = 0 := by rw [sub_smul,one_smul,hz,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hl))

theorem pair_even (i j : K) (z : ℂ) : br (z • (F.f i * F.f j)) F.parity = 0 := by
  have he : br (F.f i * F.f j) F.parity = 0 := by
    rw [br_mul_odd,ac_swap _ F.parity,ac_swap _ F.parity,F.parity_odd,F.parity_odd,
      mul_zero,zero_mul,sub_zero]
  rw [br_zero_iff,smul_mul_assoc,mul_smul_comm,(br_zero_iff _ _).mp he]

theorem pair_comm (i j k : K) (z : ℂ) : br (z • (F.f i * F.f j)) (F.f k) = 0 := by
  have he : br (F.f i * F.f j) (F.f k) = 0 := by
    rw [br_mul_odd,F.ff,F.ff,mul_zero,zero_mul,sub_zero]
  rw [br_zero_iff,smul_mul_assoc,mul_smul_comm,(br_zero_iff _ _).mp he]

theorem pair_second [DecidableEq K] (i j k l : K) (z : ℂ) :
    F.second (z • (F.f i * F.f j)) k l =
      z • ((if j = k ∧ i = l then (1:Op V) else 0) -
           (if i = k ∧ j = l then 1 else 0)) := by
  have h (u v) : ac (F.f u) (F.c v) = if u = v then 1 else 0 := by
    by_cases e : u = v
    · subst v; rw [if_pos rfl]; exact F.onSite u
    · rw [if_neg e]; exact F.offSite u v e
  have hb (a b : Op V) : br (z • a) b = z • br a b := by
    simp only [br,smul_mul_assoc,mul_smul_comm,smul_sub]
  have sub (a b c : Op V) : ac (a-b) c = ac a c - ac b c := by unfold ac; noncomm_ring
  rw [second,hb,ac_scalar_left,br_mul_odd,h,h,sub]
  by_cases hj : j = k <;> by_cases hi : i = k <;>
    simp only [hj,hi,if_true,if_false,mul_one,one_mul,mul_zero,zero_mul,true_and,
      false_and,ac_zero,h,show ∀ x : Op V, ac 0 x = 0 from fun x => by simp [ac]]

end Clifford

end FiniteCoupling
