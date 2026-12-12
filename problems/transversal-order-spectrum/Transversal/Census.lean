import Transversal.Denominator
import Transversal.Fibres
import Transversal.Certificates

/-!
Interface to the finite determinant enumeration. The sole extra input to the
upper-bound theorem is MatrixCensus. It mentions only words, matrices and
integer arithmetic. It is proved in the accompanying computer-assisted
argument, outside the Lean kernel.
-/

open Finset
noncomputable section
namespace Transversal

variable {n : ℕ}

/-- The exceptional matrices have scale 120 and no distance-one pair.
Every integral character constant on their rows is, up to translation and
relabeling, a power of one of five canonical characters. -/
def Exceptional (X : Coord n → Word n) : Prop :=
  n = 9 ∧ Scale X 120 ∧ (∀ i j, (changed (X i) (X j)).card ≠ 1) ∧
  ∃ (a : List ℕ) (k b : ℕ), (a,k,b) ∈ Fibres.classes ∧
  ∃ e : Word n ≃ Word a.length, ∀ t : Coord n → ℤ,
    (∀ i, (120:ℤ) ∣ intEval t (X i)) → ∃ d l : ℤ,
      ∀ x, (120:ℤ) ∣ intEval t x - (d + l * (Fibres.residue a (e x) : ℤ))

/-- The arithmetic result needed from the exhaustive search. Multipliers
and characters in Exceptional can equivalently be reduced modulo 120. -/
def MatrixCensus (n : ℕ) : Prop :=
  ∀ X : Coord n → Word n, (binary X).det ≠ 0 →
    (∃ q : ℕ, Spectrum n q ∧ Scale X q) ∨ Exceptional X

theorem divisor_half {m q : ℕ} (hq : 0 < q) (hd : m ∣ q) :
    m = q ∨ 2*m ≤ q := by
  obtain ⟨d,rfl⟩ := hd
  cases d with
  | zero => simp at hq
  | succ d =>
    cases d with
    | zero => simp
    | succ d =>
      right
      rw [mul_comm 2 m]
      exact Nat.mul_le_mul_left m (by omega)

theorem spectrum_dvd {m q : ℕ} (hm : 0 < m) (h : Spectrum n q) (hd : m ∣ q) :
    Spectrum n m := by
  rcases divisor_half h.1 hd with rfl | hh
  · exact h
  · simp [Spectrum] at h ⊢
    omega

private theorem factor {ω : ℂ} (hω : ω ≠ 0) (ho : ω^120 = 1)
    {t d l : ℤ} {r : ℕ} (h : (120:ℤ) ∣ t - (d + l * (r:ℤ))) :
    ω^t = ω^d * (ω^l)^r := by
  obtain ⟨z,hz⟩ := h
  have he : t = d + l * (r:ℤ) + 120*z := by omega
  rw [he,zpow_add₀ hω,zpow_mul,zpow_ofNat,ho,one_zpow,mul_one,
    zpow_add₀ hω,zpow_mul,zpow_natCast]

/-- Reject primitive order 120 even under an arbitrary word relabelling and
an unknown power of the generator. -/
theorem Exceptional.impossible {X : Coord n → Word n} (hex : Exceptional X)
    {u v : State n} (hX : Frame u X) (h : Code u v)
    {z : Fin n → ℂ} {ζ : ℂ} (hz : ∀ i, ‖z i‖ = 1) (hr : IsPrimitiveRoot ζ 120)
    (hu : ∀ x ∈ supp u, prodPhase z x = 1) (hv : ∀ x ∈ supp v, prodPhase z x = ζ) :
    False := by
  obtain ⟨hn,hq,far,a,k,b,hc,e,H⟩ := hex
  have hn' : 0 < n := by omega
  have hu' : ∀ x ∈ supp u, 1 * prodPhase z x = 1 := by simpa using hu
  obtain ⟨ω,t,hω,ho,ht,h1,h2⟩ := hX.residue_model hn' h far (by decide : 0 < 120) hq
    (norm_one : ‖(1:ℂ)‖ = 1) hz hu'
  obtain ⟨d,l,Ht⟩ := H t ht
  let ρ := ω^d
  let τ := ω^l
  have hρ : ρ ≠ 0 := zpow_ne_zero _ hω
  have hτ : τ^120 = 1 := by
    change (ω^l)^(120:ℕ) = 1
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,ho,one_zpow]
  have U : ∀ x ∈ supp u, τ ^ Fibres.residue a (e x) = ρ⁻¹ := by
    intro x hx
    have Hx : 1 = ρ * τ ^ Fibres.residue a (e x) := by
      simpa [hu x hx] using (h1 x hx).trans (factor hω ho (Ht x))
    calc
      _ = ρ⁻¹ * (ρ * τ ^ Fibres.residue a (e x)) := (inv_mul_cancel_left₀ hρ _).symm
      _ = _ := by rw [← Hx,mul_one]
  have V : ∀ x ∈ supp v, τ ^ Fibres.residue a (e x) = ρ⁻¹ * ζ := by
    intro x hx
    have Hx : ζ = ρ * τ ^ Fibres.residue a (e x) := by
      simpa [hv x hx] using (h2 x hx).trans (factor hω ho (Ht x))
    rw [Hx,inv_mul_cancel_left₀ hρ]
  have prim : IsPrimitiveRoot τ 120 := by
    refine ⟨hτ,?_⟩
    intro j hj
    obtain ⟨x,hx⟩ := supp_nonempty h.1
    obtain ⟨y,hy⟩ := supp_nonempty h.2.1
    have h1' : (ρ⁻¹)^j = 1 := by
      rw [← U x hx, ← pow_mul,mul_comm,pow_mul,hj,one_pow]
    have h2' : (ρ⁻¹ * ζ)^j = 1 := by
      rw [← V y hy, ← pow_mul,mul_comm,pow_mul,hj,one_pow]
    rw [mul_pow,h1',one_mul] at h2'
    exact hr.dvd_of_pow_eq_one _ h2'
  have test := Fibres.classes_checked a k b hc
  have c1 := (hX.full far).card
  have c2 := ((full_iff hn' h).mp (hX.full far)).card
  have p := Fibres.power_on_image test prim e (by omega : 10 ≤ (supp u).card) U
  have r := Fibres.power_on_image test prim e (by omega : 10 ≤ (supp v).card) V
  have eq := r.trans p.symm
  rw [mul_pow] at eq
  exact hr.pow_ne_one_of_pos_of_lt test.2.1 test.2.2.1
    (mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero hρ)) (eq.trans (mul_one _).symm))

/-- The only external input is the stated integer matrix classification. -/
theorem necessary_of_census (hn : 0 < n) (table : MatrixCensus n)
    {m : ℕ} (hm : Realized n m) : Spectrum n m := by
  obtain ⟨hp,u,v,z,ζ,h,hz,hr,hu,hv⟩ := hm
  have eu : ∀ x ∈ supp u, prodPhase z x = 1 := by
    intro x hx
    exact mul_right_cancel₀ (mem_supp.mp hx) ((hu x).trans (one_mul _).symm)
  have ev : ∀ x ∈ supp v, prodPhase z x = ζ := by
    intro x hx
    exact mul_right_cancel₀ (mem_supp.mp hx) (hv x)
  have eig : ∀ x ∈ supp u, 1 * prodPhase z x = 1 := by simpa using eu
  obtain ⟨X,hX,hne,hs⟩ := phase_reduction hn h.1 (norm_one : ‖(1:ℂ)‖ = 1) hz eig
  obtain ⟨x,hx⟩ := supp_nonempty h.2.1
  have hall : ∀ q : ℕ, Scale X q → m ∣ q := by
    intro q hq
    have hg := hs q hq v h x hx
    rw [one_mul,ev _ hx,zpow_natCast] at hg
    exact hr.dvd_of_pow_eq_one _ hg
  rcases table X hne with ⟨q,hq,hscale⟩ | he
  · exact spectrum_dvd hp hq (hall _ hscale)
  · rcases divisor_half (by decide : 0 < 120) (hall 120 he.2.1) with rfl | hsmall
    · exact (he.impossible hX h hz hr eu ev).elim
    · have h9 := he.1
      simp [Spectrum,h9,hp]
      omega

end Transversal
