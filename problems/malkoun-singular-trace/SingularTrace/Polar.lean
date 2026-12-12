import SingularTrace.Modulus

/-! # A polar witness in the singular case -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Complete a positive operator to an invertible one using the projection on
its null space. Only a left inverse is needed in the subsequent argument. -/
theorem fill {Y : Mat ι} (h : Y.IsHermitian) :
    ∃ P Q : Mat ι, P.IsHermitian ∧ P * P = P ∧ Y * P = 0 ∧ Q * (Y + P) = 1 := by
  let V : Mat ι := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.2.1
  have hv' : V * Vᴴ = 1 := h.eigenvectorUnitary.2.2
  let D (f : ι → ℂ) := V * diagonal f * Vᴴ
  have dm (f g : ι → ℂ) : D f * D g = D (fun i => f i * g i) := by
    calc
      _ = V * (diagonal f * (Vᴴ * V) * diagonal g) * Vᴴ := by simp only [D,mul_assoc]
      _ = _ := by rw [hv, mul_one, diagonal_mul_diagonal]
  let a : ι → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let p (i : ι) : ℂ := if a i = 0 then 1 else 0
  let q (i : ι) := (a i + p i)⁻¹
  have he : Y = D a := h.spectral_theorem
  have hp : (diagonal p).IsHermitian := by
    apply isHermitian_diagonal_iff.mpr
    intro i
    unfold p
    split <;> simp [_root_.IsSelfAdjoint]
  refine ⟨D p,D q,?_,?_,?_,?_⟩
  · show (D p)ᴴ = D p
    simp only [D, conjTranspose_mul, conjTranspose_conjTranspose, hp.eq, mul_assoc]
  · rw [dm]
    apply congrArg D
    funext i
    unfold p
    split <;> simp
  · have ez : (fun i => a i * p i) = fun _ => 0 := by
      funext i
      by_cases hi : a i = 0 <;> simp [p,hi]
    rw [he, dm, ez]
    simp [D]
  · have eo : (fun i => q i * (a i + p i)) = fun _ => 1 := by
      funext i
      refine inv_mul_cancel₀ ?_
      by_cases hi : a i = 0 <;> simp [p,hi]
    have plus : D a + D p = D (fun i => a i + p i) := by
      unfold D
      rw [← add_mul, ← mul_add, diagonal_add]
    rw [he, plus, dm, eo]
    simp [D,hv']

/-- If the left and right kernels agree, the polar factor can be completed
by the identity on the common kernel. The inclusion stated here suffices. -/
theorem polar {X : Mat ι} (hk : ∀ P : Mat ι, X * P = 0 → Xᴴ * P = 0) :
    ∃ W : Uni ι, (W : Mat ι) * X = modulus X := by
  let Y := modulus X
  have hy : Y.IsHermitian := (modulus_psd X).1
  have hsq : Y * Y = Xᴴ * X := modulus_mul X
  obtain ⟨P,Q,hp,_,hyp,hq⟩ := fill hy
  have hxp : X * P = 0 := by
    rw [← conjTranspose_mul_self_mul_eq_zero, ← hsq, mul_assoc, hyp, mul_zero]
  have hpx : P * X = 0 := by
    simpa only [conjTranspose_mul,hp.eq,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg conjTranspose (hk P hxp)
  have hpy : P * Y = 0 := by
    simpa only [conjTranspose_mul,hp.eq,hy.eq,conjTranspose_zero] using congrArg conjTranspose hyp
  have he : (X + P)ᴴ * (X + P) = (Y + P) * (Y + P)ᴴ := by
    simp only [conjTranspose_add, hp.eq, hy.eq, add_mul, mul_add, hpx, hk P hxp,
      hyp, hpy, zero_add, add_zero, hsq]
  let w := Q * (X + P)ᴴ
  have hw : w * wᴴ = 1 := by
    calc
      _ = Q * ((X+P)ᴴ * (X+P)) * Qᴴ := by
        simp only [w,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]
      _ = (Q * (Y + P)) * (Q * (Y + P))ᴴ := by rw [he]; simp only [conjTranspose_mul,mul_assoc]
      _ = 1 := by rw [hq,conjTranspose_one,mul_one]
  refine ⟨⟨w, Matrix.mul_eq_one_comm.mp hw, hw⟩,?_⟩
  change w * X = Y
  calc
    _ = Q * ((Y+P)*Y) := by
      rw [show w = Q * (X + P)ᴴ by rfl, mul_assoc, conjTranspose_add, hp.eq, add_mul,
        hpx, add_zero, add_mul, hpy, add_zero, hsq]
    _ = Y := by rw [← mul_assoc, hq, one_mul]

end
end SingularTrace
