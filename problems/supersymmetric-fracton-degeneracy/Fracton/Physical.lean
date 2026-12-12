import Fracton.Fock
import Fracton.ZeroCoupling

/-!
Standard full Fock spaces exist at all lengths. Use one choice to state
versions of the limits whose only hypotheses concern side lengths.
The frame theorems already quantify over all such choices.
-/

noncomputable section
namespace Fracton
open Filter Topology

def occupation (n : ℕ) (I : Type) [Fintype I] :
    Fock (Fock.Sites I n ⊕ Fock.Sites I n) := Classical.choice (Fock.exists_fock _)

def squareG (n m : ℕ) : ℝ :=
  ground (squareQ (occupation n (Fin (m+1))).frame)

def cubicG (n m k : ℕ) : ℝ :=
  ground (cubicQ (occupation n (Fin (m+1) × Fin (k+1))).frame)

theorem square_bounds (n m : ℕ) :
    Comparison (squareG n m) (n+1) (m+1) m :=
  square_count _ (occupation n (Fin (m+1))).frame_full

theorem cubic_bounds (n m k : ℕ) :
    Comparison (cubicG n m k) (n+1) ((m+1)*(k+1)) (m*k) :=
  cubic_count _ (occupation n (Fin (m+1) × Fin (k+1))).frame_full

theorem square_positive (n m : ℕ) : 0 < squareG n m :=
  (pow_pos (periodic_pos (Nat.succ_pos n)) _).trans_le (square_bounds n m).1

theorem cubic_positive (n m k : ℕ) : 0 < cubicG n m k :=
  (pow_pos (periodic_pos (Nat.succ_pos n)) _).trans_le (cubic_bounds n m k).1

variable {X : Type*} {f : Filter X} {L Y Z : X → ℕ}

theorem square_volume_law (hx : Tendsto (fun i => L i+1) f atTop)
    (hy : Tendsto (fun i => Y i+1) f atTop) :
    Tendsto (fun i => Real.log (squareG (L i) (Y i)) /
      ((↑(L i+1 : ℕ) : ℝ)*↑(Y i+1 : ℕ))) f (𝓝 (Real.log (1 + Real.sqrt 5))) :=
  square_limit (G := fun i => squareG (L i) (Y i)) hx hy
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) (fun _ => square_bounds _ _)

theorem cubic_volume_law (hx : Tendsto (fun i => L i+1) f atTop)
    (hy : Tendsto (fun i => Y i+1) f atTop) (hz : Tendsto (fun i => Z i+1) f atTop) :
    Tendsto (fun i => Real.log (cubicG (L i) (Y i) (Z i)) /
      ((↑(L i+1 : ℕ) : ℝ)*↑((Y i+1)*(Z i+1) : ℕ))) f (𝓝 (Real.log (1 + Real.sqrt 5))) :=
  cubic_limit (G := fun i => cubicG (L i) (Y i) (Z i)) hx hy hz
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _)
    (fun _ => cubic_bounds _ _ _)

end Fracton
