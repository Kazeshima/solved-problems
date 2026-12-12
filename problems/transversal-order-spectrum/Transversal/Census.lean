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

/-- The order concerns all logical eigenvalues together. The reference
eigenvalue is one, so a scalar power has to fix every other eigenvalue. -/
def JointOrder {k : ℕ} (ζ : Fin k → ℂ) (m : ℕ) : Prop :=
  0 < m ∧ (∀ i, ζ i ^ m = 1) ∧
  ∀ q : ℕ, 0 < q → (∀ i, ζ i ^ q = 1) → m ≤ q

theorem JointOrder.dvd {k m : ℕ} {ζ : Fin k → ℂ} (h : JointOrder ζ m)
    (q : ℕ) (hq : ∀ i, ζ i ^ q = 1) : m ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have rem : ∀ i, ζ i ^ (q % m) = 1 := by
    intro i
    have e := hq i
    rwa [← Nat.mod_add_div q m, pow_add, pow_mul, h.2.1 i, one_pow, mul_one] at e
  exact (not_le_of_gt (Nat.mod_lt q h.1)) (h.2.2 _ (Nat.pos_of_ne_zero hn) rem)

/-- One reference eigenvector and k companions span an exact code with
K = k + 1. Pairwise Knill–Laflamme tests in this basis impose detection
on the entire span. The scalar η allows arbitrary global normalization. -/
structure DiagonalBasis (n : ℕ) where
  k : ℕ
  positive : 0 < k
  u : State n
  v : Fin k → State n
  η : ℂ
  z : Fin n → ℂ
  ζ : Fin k → ℂ
  reference : ∀ i, Code u (v i)
  pairs : ∀ i j, i ≠ j → Code (v i) (v j)
  scalar : ‖η‖ = 1
  unit : ∀ j, ‖z j‖ = 1
  fixed : ∀ x ∈ supp u, η * prodPhase z x = 1
  eigen : ∀ i, ∀ x ∈ supp (v i), η * prodPhase z x = ζ i

def Eigenbasis (n m : ℕ) : Prop := ∃ B : DiagonalBasis n, JointOrder B.ζ m

theorem Realized.eigenbasis {m : ℕ} (hm : Realized n m) : Eigenbasis n m := by
  obtain ⟨hp,u,v,z,ζ,h,hz,hr,hu,hv⟩ := hm
  let B : DiagonalBasis n :=
    { k := 1
      positive := by decide
      u := u
      v := fun _ => v
      η := 1
      z := z
      ζ := fun _ => ζ
      reference := fun _ => h
      pairs := fun i j hne => (hne (Subsingleton.elim _ _)).elim
      scalar := norm_one
      unit := hz
      fixed := by
        intro x hx
        rw [one_mul]
        exact mul_right_cancel₀ (mem_supp.mp hx) ((hu x).trans (one_mul _).symm)
      eigen := by
        intro i x hx
        rw [one_mul]
        exact mul_right_cancel₀ (mem_supp.mp hx) (hv x) }
  exact ⟨B,hp,fun _ => hr.pow_eq_one,fun q hq hfix =>
    Nat.le_of_dvd hq (hr.dvd_of_pow_eq_one _ (hfix 0))⟩

theorem DiagonalBasis.normalized (B : DiagonalBasis n) : innerC B.u B.u = 1 :=
  (B.reference ⟨0,B.positive⟩).1

/-- A single matrix bounds the order of the entire collection. -/
theorem DiagonalBasis.reduce (B : DiagonalBasis n) (hn : 0 < n) :
    ∃ X : Coord n → Word n, Frame B.u X ∧ (binary X).det ≠ 0 ∧
    ∀ q : ℕ, Scale X q → ∀ i, B.ζ i ^ q = 1 := by
  obtain ⟨X,hX,hne,hs⟩ := phase_reduction hn B.normalized B.scalar B.unit B.fixed
  refine ⟨X,hX,hne,?_⟩
  intro q hq i
  obtain ⟨x,hx⟩ := supp_nonempty (B.reference i).2.1
  have hg := hs q hq _ (B.reference i) x hx
  rwa [B.eigen i _ hx,zpow_natCast] at hg

/-- Finiteness is unconditional. No determinant census is needed. -/
theorem DiagonalBasis.finite_order (B : DiagonalBasis n) (hn : 0 < n) :
    ∃ m : ℕ, JointOrder B.ζ m := by
  classical
  obtain ⟨X,_,hne,hs⟩ := B.reduce hn
  let d := (binary X).det
  have hscale : Scale X d.natAbs := by
    rw [Int.natCast_natAbs]
    by_cases h : 0 ≤ d
    · rw [abs_of_nonneg h]
      exact det_scale X
    · rw [abs_of_neg (not_le.mp h)]
      obtain ⟨Y,hY⟩ := det_scale X
      exact ⟨-Y, by rw [Matrix.mul_neg, hY, neg_smul]⟩
  have hex : ∃ q : ℕ, 0 < q ∧ ∀ i, B.ζ i ^ q = 1 :=
    ⟨d.natAbs,Int.natAbs_pos.mpr hne,hs d.natAbs hscale⟩
  exact ⟨Nat.find hex,(Nat.find_spec hex).1,(Nat.find_spec hex).2,
    fun _ hq hfix => Nat.find_min' hex ⟨hq,hfix⟩⟩

/-- Exclude order 120 for an arbitrary collection of companion eigenvectors.
Even when no pair of eigenvalues has ratio of order 120, a common power
smaller than 120 trivializes the logical action. -/
theorem Exceptional.no_eigenbasis {X : Coord n → Word n} (hex : Exceptional X)
    {k : ℕ} {u : State n} {v : Fin k → State n} (hX : Frame u X)
    (hu : innerC u u = 1) (h : ∀ i, Code u (v i))
    {η : ℂ} {z : Fin n → ℂ} {ζ : Fin k → ℂ} (he : ‖η‖ = 1)
    (hz : ∀ i, ‖z i‖ = 1)
    (hr : ∀ q : ℕ, (∀ i, ζ i ^ q = 1) → 120 ∣ q)
    (eu : ∀ x ∈ supp u, η * prodPhase z x = 1)
    (ev : ∀ i, ∀ x ∈ supp (v i), η * prodPhase z x = ζ i) : False := by
  obtain ⟨hn,hq,far,a,j,b,hc,e,H⟩ := hex
  have hn' : 0 < n := by omega
  obtain ⟨ω,t,hω,ho,ht,h1,h2⟩ := hX.residue_model hn' far (by decide : 0 < 120) hq
    he hz eu
  obtain ⟨d,l,Ht⟩ := H t ht
  let ρ := ω^d
  let τ := ω^l
  have hρ : ρ ≠ 0 := zpow_ne_zero _ hω
  have hτ : τ^120 = 1 := by
    change (ω^l)^(120:ℕ) = 1
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,ho,one_zpow]
  have U : ∀ x ∈ supp u, τ ^ Fibres.residue a (e x) = ρ⁻¹ := by
    intro x hx
    have Hx : 1 = ρ * τ ^ Fibres.residue a (e x) :=
      (eu x hx).symm.trans ((h1 x hx).trans (factor hω ho (Ht x)))
    calc
      _ = ρ⁻¹ * (ρ * τ ^ Fibres.residue a (e x)) := (inv_mul_cancel_left₀ hρ _).symm
      _ = _ := by rw [← Hx,mul_one]
  have V : ∀ i, ∀ x ∈ supp (v i), τ ^ Fibres.residue a (e x) = ρ⁻¹ * ζ i := by
    intro i x hx
    have Hx : ζ i = ρ * τ ^ Fibres.residue a (e x) :=
      (ev i x hx).symm.trans ((h2 _ (h i) x hx).trans (factor hω ho (Ht x)))
    rw [Hx,inv_mul_cancel_left₀ hρ]
  have prim : IsPrimitiveRoot τ 120 := by
    refine ⟨hτ,?_⟩
    intro r hj
    obtain ⟨x,hx⟩ := supp_nonempty hu
    have h1' : (ρ⁻¹)^r = 1 := by
      rw [← U x hx, ← pow_mul,mul_comm,pow_mul,hj,one_pow]
    apply hr
    intro i
    obtain ⟨y,hy⟩ := supp_nonempty (h i).2.1
    have h2' : (ρ⁻¹ * ζ i)^r = 1 := by
      rw [← V i y hy, ← pow_mul,mul_comm,pow_mul,hj,one_pow]
    rwa [mul_pow,h1',one_mul] at h2'
  have test := Fibres.classes_checked a j b hc
  have c1 := (hX.full far).card
  have p := Fibres.power_on_image test prim e (by omega : 10 ≤ (supp u).card) U
  have smaller : 120 ∣ j := by
    apply hr
    intro i
    have c2 := ((full_iff hn' (h i)).mp (hX.full far)).card
    have r := Fibres.power_on_image test prim e (by omega : 10 ≤ (supp (v i)).card) (V i)
    have eq := r.trans p.symm
    rw [mul_pow] at eq
    exact mul_left_cancel₀ (pow_ne_zero j (inv_ne_zero hρ)) (eq.trans (mul_one _).symm)
  exact (not_le_of_gt test.2.2.1) (Nat.le_of_dvd test.2.1 smaller)

/-- Reject primitive order 120 even under an arbitrary word relabelling and
an unknown power of the generator. -/
theorem Exceptional.impossible {X : Coord n → Word n} (hex : Exceptional X)
    {u v : State n} (hX : Frame u X) (h : Code u v)
    {z : Fin n → ℂ} {ζ : ℂ} (hz : ∀ i, ‖z i‖ = 1) (hr : IsPrimitiveRoot ζ 120)
    (hu : ∀ x ∈ supp u, prodPhase z x = 1) (hv : ∀ x ∈ supp v, prodPhase z x = ζ) :
    False := by
  exact hex.no_eigenbasis (k := 1) (v := fun _ => v) (ζ := fun _ => ζ)
    hX h.1 (fun _ => h) (norm_one : ‖(1:ℂ)‖ = 1) hz
    (fun q hq => hr.dvd_of_pow_eq_one q (hq 0))
    (by simpa using hu) (fun _ => by simpa using hv)

/-- The upper theorem for any number of logical eigenvectors. -/
theorem Eigenbasis.necessary {m : ℕ} (hm : Eigenbasis n m) (hn : 0 < n)
    (table : MatrixCensus n) : Spectrum n m := by
  obtain ⟨B,hr⟩ := hm
  obtain ⟨X,hX,hne,hs⟩ := B.reduce hn
  have hp := hr.1
  rcases table X hne with ⟨q,hq,hscale⟩ | hexc
  · exact spectrum_dvd hp hq (hr.dvd _ (hs _ hscale))
  · have hd := hr.dvd _ (hs _ hexc.2.1)
    rcases divisor_half (by decide : 0 < 120) hd with rfl | hsmall
    · exact (hexc.no_eigenbasis hX B.normalized B.reference B.scalar B.unit
        hr.dvd B.fixed B.eigen).elim
    · have h9 := hexc.1
      simp [Spectrum,h9,hp]
      omega

/-- The only external input is the stated integer matrix classification. -/
theorem necessary_of_census (hn : 0 < n) (table : MatrixCensus n)
    {m : ℕ} (hm : Realized n m) : Spectrum n m :=
  hm.eigenbasis.necessary hn table

end Transversal
