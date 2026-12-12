import Transversal.Frame
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
Derive the arithmetic obstruction from complex amplitudes. A binary affine
matrix works simultaneously for the other logical eigenstates. The scale may
be the determinant or any smaller common denominator of its inverse.
-/

open Finset
noncomputable section

namespace Transversal

variable {n : ℕ}

/-- An integral scale for the inverse of an affine evaluation matrix. -/
def Scale (X : Coord n → Word n) (q : ℤ) : Prop :=
  ∃ B : Matrix (Coord n) (Coord n) ℤ, binary X * B = q • (1 : Matrix _ _ ℤ)

theorem det_scale (X : Coord n → Word n) : Scale X (binary X).det :=
  ⟨(binary X).adjugate,Matrix.mul_adjugate _⟩

private def turn (t : ℝ) : ℂ :=
  Complex.exp ((t:ℂ) * (2 * (Real.pi:ℂ) * Complex.I))

private theorem turn_integral (t : ℝ) : turn t = 1 ↔ ∃ k : ℤ, t = k := by
  rw [turn,Complex.exp_eq_one_iff]
  have h : 2 * (Real.pi:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simp) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [mul_left_inj' h, ← Complex.ofReal_intCast, Complex.ofReal_inj]

private theorem turn_zsmul (t : ℝ) (q : ℤ) : turn (q*t) = turn t ^ q := by
  rw [turn,turn,Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc,Complex.exp_int_mul]

private def angle (z : ℂ) : ℝ := Complex.arg z / (2 * Real.pi)

private theorem turn_angle {z : ℂ} (h : ‖z‖ = 1) : turn (angle z) = z := by
  have hp : (2:ℂ) * Real.pi ≠ 0 :=
    mul_ne_zero (by simp) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [turn,angle,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← mul_assoc,div_mul_cancel₀ _ hp]
  simpa [h] using Complex.norm_mul_exp_arg_mul_I z

private def coeff (η : ℂ) (z : Fin n → ℂ) : Coord n → ℝ
  | none => angle η
  | some i => angle (z i)

private theorem eval_coeff {η : ℂ} {z : Fin n → ℂ} (he : ‖η‖ = 1)
    (hz : ∀ i, ‖z i‖ = 1) (x : Word n) :
    turn (affine (coeff η z) x) = η * prodPhase z x := by
  unfold affine turn prodPhase
  rw [Fintype.sum_option,Complex.ofReal_add,add_mul,Complex.exp_add,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  congr 1
  · simp only [coeff,feature,mul_one]
    exact turn_angle he
  · refine prod_congr rfl ?_
    intro i _
    cases h : x i
    · simp [feature,h]
    · simp only [coeff,feature,h,if_true,mul_one]
      exact turn_angle (hz i)

/-- The same integer vector represents the scaled phase on the original
support and on every companion support. -/
theorem Frame.integral {u : State n} {X : Coord n → Word n} (h : Frame u X)
    (hn : 0 < n) {q : ℤ} (hq : Scale X q) (c : Coord n → ℝ)
    (hc : ∀ x ∈ supp u, ∃ k : ℤ, affine c x = k) :
    ∃ b : Coord n → ℤ, (∀ x ∈ supp u,
      (q:ℝ) * affine c x = ↑(∑ j, b j * bit j x)) ∧ ∀ v, Code u v → ∀ x ∈ supp v,
      (q:ℝ) * affine c x = ↑(∑ j, b j * bit j x) := by
  classical
  obtain ⟨B,hB⟩ := hq
  have hz : ∀ i, ∃ k : ℤ, X i ∈ supp u → affine c (X i) = k := by
    intro i
    by_cases hi : X i ∈ supp u
    · obtain ⟨k,hk⟩ := hc _ hi
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose z hz using hz
  let b := B.mulVec z
  have hm : (binary X).mulVec b = q • z := by
    rw [show b = B.mulVec z from rfl,Matrix.mulVec_mulVec,hB,
        Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  let d : Coord n → ℝ := fun i => (q:ℝ)*c i - b i
  have hd : ∀ x, affine d x = (q:ℝ) * affine c x - ↑(∑ j, b j * bit j x) := by
    intro x
    simp only [d,affine,sub_mul,sum_sub_distrib,mul_sum,Int.cast_sum,
      Int.cast_mul,bit_real,mul_assoc]
  have hu : ∀ x ∈ supp u, affine d x = 0 := by
    apply h.spans
    intro i hi
    rw [hd,hz _ hi]
    have eq := congrFun hm i
    change dotProduct (fun j => bit j (X i)) b = q * z i at eq
    rw [dotProduct_comm] at eq
    change (∑ j, b j * bit j (X i)) = q * z i at eq
    rw [eq,Int.cast_mul,sub_self]
  refine ⟨b,?_,?_⟩
  · intro x hx
    have ht := hu x hx
    rw [hd,sub_eq_zero] at ht
    exact ht
  intro v hv x hx
  have ht := (same_affine_relations hn hv d).mp hu x hx
  rw [hd,sub_eq_zero] at ht
  exact ht

/-- After a single global phase normalization, every common denominator
annihilates the logical action simultaneously on every companion support. -/
theorem phase_reduction (hn : 0 < n) {u : State n} (hu : innerC u u = 1)
    {η : ℂ} {z : Fin n → ℂ} (he : ‖η‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (eig : ∀ x ∈ supp u, η * prodPhase z x = 1) :
    ∃ X : Coord n → Word n, Frame u X ∧ (binary X).det ≠ 0 ∧
      ∀ q : ℤ, Scale X q → ∀ v, Code u v → ∀ x ∈ supp v, (η * prodPhase z x)^q = 1 := by
  obtain ⟨X,hX⟩ := frame_exists hu
  refine ⟨X,hX,hX.det_ne_zero,?_⟩
  intro q hq
  have hc : ∀ x ∈ supp u, ∃ k : ℤ, affine (coeff η z) x = k := by
    intro x hx
    rw [← turn_integral,eval_coeff he hz,eig x hx]
  obtain ⟨b,_,hb⟩ := hX.integral hn hq _ hc
  intro v hv x hx
  rw [← eval_coeff he hz,← turn_zsmul,turn_integral]
  exact ⟨_,hb v hv x hx⟩

/-- A necessary matrix condition on the order of every witness to Realized.
The same matrix detects a possible deficiency of affine rank by a pair of rows
at Hamming distance one. -/
theorem Realized.reduction {m : ℕ} (hn : 0 < n) (hm : Realized n m) :
    ∃ X : Coord n → Word n, (binary X).det ≠ 0 ∧
      m ∣ (binary X).det.natAbs ∧ ∀ q : ℤ, Scale X q → m ∣ q.natAbs := by
  obtain ⟨_,u,v,z,ζ,h,hz,hr,hu,hv⟩ := hm
  have eig : ∀ x ∈ supp u, 1 * prodPhase z x = 1 := by
    intro x hx
    rw [one_mul]
    exact mul_right_cancel₀ (mem_supp.mp hx) ((hu x).trans (one_mul _).symm)
  obtain ⟨X,_,hne,hs⟩ := phase_reduction hn h.1 (norm_one : ‖(1:ℂ)‖ = 1) hz eig
  obtain ⟨x,hx⟩ := supp_nonempty h.2.1
  have he := mul_right_cancel₀ (mem_supp.mp hx) (hv x)
  have hall : ∀ q : ℤ, Scale X q → m ∣ q.natAbs := by
    intro q hq
    have hg := hs q hq v h x hx
    rw [one_mul,he,hr.zpow_eq_one_iff_dvd] at hg
    simpa using Int.natAbs_dvd_natAbs.mpr hg
  exact ⟨X,hne,hall _ (det_scale X),hall⟩


def intEval (b : Coord n → ℤ) (x : Word n) : ℤ :=
  ∑ j, b j * bit j x

/-- At full rank, a positive scale gives a character of the binary matrix
modulo that scale. Its exponents reproduce the reference support and
those of all companion logical eigenvectors. -/
theorem Frame.residue_model {u : State n} {X : Coord n → Word n} (h : Frame u X)
    (hn : 0 < n) (far : ∀ i j, (changed (X i) (X j)).card ≠ 1)
    {q : ℕ} (hp : 0 < q) (hq : Scale X q)
    {η : ℂ} {z : Fin n → ℂ} (he : ‖η‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (eig : ∀ x ∈ supp u, η * prodPhase z x = 1) :
    ∃ (ω : ℂ) (t : Coord n → ℤ), ω ≠ 0 ∧ ω^q = 1 ∧
      (∀ i, (q:ℤ) ∣ intEval t (X i)) ∧
      (∀ x ∈ supp u, η * prodPhase z x = ω ^ intEval t x) ∧
      (∀ v, Code u v → ∀ x ∈ supp v, η * prodPhase z x = ω ^ intEval t x) := by
  let c := coeff η z
  have hc : ∀ x ∈ supp u, ∃ k : ℤ, affine c x = k := by
    intro x hx
    rw [← turn_integral,eval_coeff he hz,eig x hx]
  obtain ⟨t,hu,hw⟩ := h.integral hn hq c hc
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  let ω := turn (1 / (q:ℝ))
  have home : ω ^ q = 1 := by
    rw [← zpow_natCast,show ω = turn (1 / (q:ℝ)) from rfl,← turn_zsmul,
        Int.cast_natCast,mul_one_div_cancel hq0,turn_integral]
    exact ⟨1,by simp⟩
  have agree : ∀ x : Word n, ((q:ℤ):ℝ) * affine c x = ↑(intEval t x) →
      η * prodPhase z x = ω ^ intEval t x := by
    intro x hx
    rw [← eval_coeff he hz, show ω = turn (1 / (q:ℝ)) from rfl, ← turn_zsmul, ← hx]
    congr 1
    rw [Int.cast_natCast]
    change affine c x = _
    field_simp
  refine ⟨ω,t,Complex.exp_ne_zero _,home,?_,fun x hx => agree x (hu x hx),
    fun v hv x hx => agree x (hw v hv x hx)⟩
  intro i
  have hm : X i ∈ supp u := by
    by_contra hneg
    obtain ⟨j,hj⟩ := h.padding i hneg
    exact far i j hj
  obtain ⟨k,hk⟩ := hc _ hm
  refine ⟨k, Int.cast_injective (α := ℝ) ?_⟩
  rw [intEval, ← hu _ hm, hk, Int.cast_mul]

end Transversal
