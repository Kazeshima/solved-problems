import Fracton.Comparison
import Fracton.Difference
import Fracton.Hodge
import Fracton.Entropy

/-!
Physical supercharges at g = 0 and the thermodynamic entropy.
The three side lengths are n+1, m+1, k+1, including the periodic lengths one and two.
-/

noncomputable section
namespace Fracton
open Module LinearMap Filter Topology
open scoped Kronecker

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {n m k : ℕ}

def ground (q : Op V) : ℝ := dim (ker (hamiltonian q))

theorem ground_adjoint (q : Op V) (hq : ∀ x, q (q x) = 0) : ground (adjoint q) = count q := by
  have he : hamiltonian (adjoint q) = hamiltonian q := by
    rw [hamiltonian,hamiltonian,adjoint_adjoint,add_comm]
  rw [ground,he,ground_count q hq]

theorem ground_neg (q : Op V) : ground (-q) = ground q := by
  simp [ground,hamiltonian,neg_comp,comp_neg]

/-- Eq. (3.1). The factors of the cubic term are in reversed order under the adjoint. -/
def squareQ (F : Frame V (Fin (m+1)) n) : Op V :=
  -adjoint (∑ i, ∑ x, ((F.D x i).c - (F.D x (shift i)).c) *
    (F.C (shift x) i).c * (F.C x i).c)

/-- Eq. (3.7). -/
def cubicQ (F : Frame V (Fin (m+1) × Fin (k+1)) n) : Op V :=
  adjoint (∑ p : Fin (m+1) × Fin (k+1), ∑ x,
    ((F.D x p).c - (F.D x (shift p.1,p.2)).c - (F.D x (p.1,shift p.2)).c +
      (F.D x (shift p.1,shift p.2)).c) * (F.C (shift x) p).c * (F.C x p).c)

theorem square_charge (F : Frame V (Fin (m+1)) n) :
    squareQ F = -adjoint (F.charge (diff m)) := by
  simp only [squareQ,Frame.charge,Frame.grid,Frame.along,row_periodic,square_edge,Frame.vertex]

theorem cubic_charge (F : Frame V (Fin (m+1) × Fin (k+1)) n) :
    cubicQ F = adjoint (F.charge (diff m ⊗ₖ diff k)) := by
  have he (x) (p : Fin (m+1) × Fin (k+1)) : F.edge (diff m ⊗ₖ diff k) x p =
      (F.D x p).c - (F.D x (shift p.1,p.2)).c - (F.D x (p.1,shift p.2)).c +
      (F.D x (shift p.1,shift p.2)).c := cubic_edge F x p.1 p.2
  simp only [cubicQ,Frame.charge,Frame.grid,Frame.along,row_periodic,he,Frame.vertex]

theorem square_count (F : Frame V (Fin (m+1)) n) (hF : F.Full) :
    Comparison (ground (squareQ F)) (n+1) (m+1) m := by
  rw [square_charge,ground_neg,ground_adjoint _ (F.charge_nil _)]
  simpa using F.comparison (diff m) hF (square_dual m)

theorem cubic_count (F : Frame V (Fin (m+1) × Fin (k+1)) n) (hF : F.Full) :
    Comparison (ground (cubicQ F)) (n+1) ((m+1)*(k+1)) (m*k) := by
  rw [cubic_charge,ground_adjoint _ (F.charge_nil _)]
  simpa using F.comparison (diff m ⊗ₖ diff k) hF (cubic_dual m k)

theorem square_error (F : Frame V (Fin (m+1)) n) (hF : F.Full) :
    |Real.log (ground (squareQ F)) / ((↑(n+1 : ℕ) : ℝ)*↑(m+1 : ℕ)) - Real.log α| ≤
      Real.log 2 / ↑(n+1 : ℕ) + (1 - (m:ℝ)/↑(m+1 : ℕ))*Real.log (4/α) :=
  finite_estimate (Nat.succ_pos _) (Nat.succ_pos _) (Nat.le_succ _) (square_count F hF)

theorem cubic_error (F : Frame V (Fin (m+1) × Fin (k+1)) n) (hF : F.Full) :
    |Real.log (ground (cubicQ F)) / ((↑(n+1 : ℕ) : ℝ)*↑((m+1)*(k+1) : ℕ)) - Real.log α| ≤
      Real.log 2 / ↑(n+1 : ℕ) +
        (1 - (↑(m*k : ℕ):ℝ)/↑((m+1)*(k+1) : ℕ))*Real.log (4/α) :=
  finite_estimate (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (cubic_count F hF)

section Limits
variable {X : Type*} {f : Filter X} {L Y Z : X → ℕ}
    {H : X → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, FiniteDimensional ℂ (H i)]

/-- Square-lattice entropy per site in any simultaneous thermodynamic limit. -/
theorem square_entropy (F : ∀ i, Frame (H i) (Fin (Y i+1)) (L i))
    (hF : ∀ i, (F i).Full) (hx : Tendsto (fun i => L i+1) f atTop)
    (hy : Tendsto (fun i => Y i+1) f atTop) :
    Tendsto (fun i => Real.log (ground (squareQ (F i))) /
      ((↑(L i+1 : ℕ) : ℝ)*↑(Y i+1 : ℕ))) f (𝓝 (Real.log α)) :=
  square_limit (G := fun i => ground (squareQ (F i))) hx hy
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) (fun i => square_count (F i) (hF i))

/-- Cubic-lattice entropy per site in any simultaneous thermodynamic limit. -/
theorem cubic_entropy (F : ∀ i, Frame (H i) (Fin (Y i+1) × Fin (Z i+1)) (L i))
    (hF : ∀ i, (F i).Full) (hx : Tendsto (fun i => L i+1) f atTop)
    (hy : Tendsto (fun i => Y i+1) f atTop) (hz : Tendsto (fun i => Z i+1) f atTop) :
    Tendsto (fun i => Real.log (ground (cubicQ (F i))) /
      ((↑(L i+1 : ℕ) : ℝ)*↑((Y i+1)*(Z i+1) : ℕ))) f (𝓝 (Real.log α)) :=
  cubic_limit (G := fun i => ground (cubicQ (F i))) hx hy hz
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _)
    (fun i => cubic_count (F i) (hF i))

end Limits
end Fracton
