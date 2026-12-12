import FiniteCoupling.Bands
import FiniteCoupling.FreePart

/-! Expansion of the full Hamiltonian in the real coupling. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap
open scoped InnerProductSpace

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {K : Type} [Fintype K] {n m : ℕ}

def total (u q₀ : Op V) (g : ℝ) : Op V := (g:ℂ) • u + q₀

def cross (u q₀ : Op V) : Op V := ac (star u) q₀ + ac u (star q₀)

def shifted (n m : ℕ) (u q₀ : Op V) : Op V :=
  cross u q₀ + ((∑ p : Fin n, ∑ r : Fin m, freq p r : ℝ) : ℂ) • (1 : Op V)

omit [FiniteDimensional ℂ V] in
theorem total_nil {u q₀ : Op V} (hu : u*u = 0) (hq : q₀*q₀ = 0) (ha : ac u q₀ = 0)
    (g : ℝ) : total u q₀ g * total u q₀ g = 0 := by
  simp only [total,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hu,hq,smul_zero,
    zero_add,add_zero,← smul_add]
  rw [add_comm]
  exact congrArg (fun x : Op V => (g:ℂ) • x) ha |>.trans (smul_zero _)

theorem expand (u q₀ : Op V) (g : ℝ) :
    ham (total u q₀ g) = ((g^2 : ℝ):ℂ) • ham u + (g:ℂ) • cross u q₀ + ham q₀ := by
  simp only [ham,total,cross,ac,star_add,star_smul,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,Complex.ofReal_pow,smul_smul,smul_add]
  simp only [Complex.star_def,Complex.conj_ofReal,sq]
  abel

omit [FiniteDimensional ℂ V] in
theorem form_add (x y : Op V) (v : V) : form (x+y) v = form x v + form y v := by
  rw [form,add_apply,inner_add_left,Complex.add_re,form,form]

omit [FiniteDimensional ℂ V] in
theorem form_smul (t : ℝ) (x : Op V) (v : V) : form ((t:ℂ) • x) v = t * form x v := by
  rw [form,smul_apply,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

omit [FiniteDimensional ℂ V] in
theorem form_one (v : V) : form (1 : Op V) v = ‖v‖^2 := by
  rw [form,End.one_apply,inner_self_eq_norm_sq_to_K]
  change Complex.re ((‖v‖:ℂ)^2) = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

variable {u q₀ : Op V} {E : W →ₗ[ℂ] V} {C : OrthonormalBasis K ℂ W}

def Bands.toFree (d : Bands E (shifted n m u q₀) C n m)
    (hu : ham u = (volume n m:ℂ) • (1 : Op V))
    (ha : ∀ x, ‖ham q₀ x‖ ≤ 8*volume n m*‖x‖) (g : ℝ) :
    FreePart (total u q₀ g) q₀ E (freeMin n m g) g (fastGap n m) (8*volume n m) where
  B := shifted n m u q₀
  iso := d.iso
  norm := ha
  gap := d.gap
  minimum := d.minimum
  energy := by
    intro x
    rw [expand,hu,form_add,form_add,form_smul,form_smul,form_one,form_smul,
      shifted,form_add,form_smul,form_one,freeMin]
    ring

end FiniteCoupling
