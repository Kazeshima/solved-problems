import FiniteCoupling.Strong
import FiniteCoupling.Cross
import FiniteCoupling.Spectators
import FiniteCoupling.Local
import FiniteCoupling.Contract

/-! The two formulas for the full multiplicity in the Fourier description.
The variables n,m are one less than the side lengths X,Y. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] {n m : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- The extra modes are indexed by S. For X>2 they are the Y−1 nonzero
transverse frequencies of the horizontally uniform d mode. For X=2 this
set is empty, since those modes are spectators. -/
structure Fourier (n : ℕ) {m : ℕ} (σ : S → Fin m) (g : ℝ)
    (u q₀ D : Op V) (E : W →ₗ[ℂ] V) where
  uniform : ham u = (volume n m:ℂ) • (1 : Op V)
  locality : Local n m q₀
  F : Clifford W (Free (Fin m ⊕ S) (Fin n))
  O : Occupations F
  frequencies : Bands E (shifted n m u q₀) O.B n m
  edges : Momentum F (weight n σ) E q₀
  symmetry : Symmetry (total u q₀ |g|) D
  charges : Graded O E symmetry

variable {u q₀ D : Op V} {E : W →ₗ[ℂ] V} {Q : Op H} {g : ℝ}

theorem active_four {σ : S → Fin m} (hn : 0 < n) (hm : 0 < m)
    (hs : ∀ _ : S, 2 ≤ n) (hg : limitG n m < |g|) (L : Fourier n σ g u q₀ D E) :
    ∃ e, 0 < e ∧ e ≤ freeMin n m |g| + 8*volume n m ∧ Ground (total u q₀ |g|) e 4 := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp := (limitG_floor hn hm).trans hg
  exact strong L.symmetry (L.frequencies.toFree L.uniform L.locality.norm |g|) L.O
    L.charges (L.edges.edges L.frequencies.iso) (weight_cut hn hm σ hs) (by linarith) (freeMin_pos hp _ _)
    (fastGap_pos n m) (gapSize_pos n m) (cutoff hg)

/-- Horizontal side at least three. -/
theorem wide (hn : 2 ≤ n) (hm : 0 < m) (hg : limitG n m < |g|)
    (L : Fourier n (_root_.id : Fin m → Fin m) g u q₀ D E)
    (t : Spectators Q (total u q₀ |g|) (n+1)) :
    ∃ e, 0 < e ∧ Ground Q e (4*2^(n+1)) := by
  obtain ⟨e,hp,_,h⟩ := active_four (by omega) hm (fun _ => hn) hg L
  rw [Nat.mul_comm]
  exact ⟨e,hp,t.transfer h⟩

/-- Horizontal side two, including the 2 × 2 case. -/
theorem two (hm : 0 < m) (hg : limitG 1 m < |g|)
    (L : Fourier 1 (Empty.elim : Empty → Fin m) g u q₀ D E)
    (t : Spectators Q (total u q₀ |g|) (m+2)) :
    ∃ e, 0 < e ∧ Ground Q e (2^(m+1+3)) := by
  obtain ⟨e,hp,_,h⟩ := active_four (by decide) hm (fun a => a.elim) hg L
  rw [show m+1+3 = (m+2)+2 by omega,pow_add]
  exact ⟨e,hp,t.transfer h⟩

end FiniteCoupling
