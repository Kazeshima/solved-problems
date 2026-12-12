import SmallCoupling.Doublets
import SmallCoupling.Particle

/-! An intrinsic quartet symmetry on every nonzero energy space. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

namespace ParticleHole

variable {q C B : Op V} (s : ParticleHole q C B)

include s

theorem commute_c : C * H q = H q * C := by
  have t := conjugate_star s.c s.cc s.cq
  rw [star_star] at t
  rw [H,ac,mul_add,← mul_assoc,← mul_assoc,s.cq,t,
    mul_assoc,mul_assoc q,t,s.cq,add_mul,mul_assoc,mul_assoc (star q),add_comm]

theorem commute_b : B * H q = H q * B := by
  have t := conjugate_star s.b s.bb s.bq
  rw [star_neg,star_star] at t
  rw [H,ac,mul_add,← mul_assoc,← mul_assoc,s.bq,t,
    mul_assoc,mul_assoc (-q),t,s.bq,add_mul]
  noncomm_ring

theorem square_c : q*C*(q*C) = q*star q := by
  rw [mul_assoc,← mul_assoc C,s.cq,mul_assoc _ C,s.cc,mul_one]

theorem square_b : q*B*(q*B) = -(q*star q) := by
  rw [mul_assoc,← mul_assoc B,s.bq,mul_assoc _ B,s.bb,mul_one,mul_neg]

theorem cross : q*C*(q*B) = -(q*B*(q*C)) := by
  rw [mul_assoc,← mul_assoc C,s.cq,mul_assoc _ C,s.cb,
    mul_assoc q B,← mul_assoc B,s.bq,mul_assoc _ B,neg_mul,mul_neg,neg_neg]

omit s in
theorem maps_bottom {T : Op V} {E : ℝ} (h : ac q q = 0) (t : T*H q = H q*T)
    (x : V) (hx : x ∈ bottom q E) : (q*T) x ∈ bottom q E := by
  have e : T x ∈ space q E := by
    rw [mem_space,← mul_apply,← t,mul_apply,mem_space.mp hx.1,map_smul]
  exact ⟨(preserve h e).1,nil_apply h _⟩

theorem even_bottom [FiniteDimensional ℂ V] {E : ℝ} (h : ac q q = 0) (e : E ≠ 0) :
    Even (finrank ℂ (bottom q E)) := by
  let j : End ℂ (bottom q E) := (q*C).toLinearMap.restrict (maps_bottom h s.commute_c)
  let k : End ℂ (bottom q E) := (q*B).toLinearMap.restrict (maps_bottom h s.commute_b)
  apply even_via_det j k (z := E) (by exact_mod_cast e)
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (q*C*(q*C)) x = (E:ℂ) • (x:V)
    rw [s.square_c]
    exact on_bottom x.property
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (q*B*(q*B)) x = -(E:ℂ) • (x:V)
    rw [s.square_b,neg_apply,mul_apply,on_bottom x.property,neg_smul]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (q*C*(q*B)) x = (-(q*B*(q*C))) x
    rw [s.cross]

end ParticleHole

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V]

theorem four_dvd (g : ℝ) {E : ℝ} (e : E ≠ 0) :
    4 ∣ finrank ℂ (space (L.Q g) E) := by
  obtain ⟨C,B,s⟩ := L.particle_hole g
  obtain ⟨d,w⟩ := s.even_bottom (L.Q_nil g) e
  rw [doublets (L.Q_nil g) e,w]
  exact ⟨d,by omega⟩

end Chain
end SmallCoupling
