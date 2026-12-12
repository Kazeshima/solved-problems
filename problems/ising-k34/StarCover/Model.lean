import StarCover.SpinSum
import StarCover.Conversion

/-!
Arbitrary finite covers of K₃,₄ in permutation coordinates. The three
matchings at one degree-three vertex can be made the identity by
labelling its three neighbouring fibres. No restriction is imposed on
the nine remaining permutations.
-/

namespace StarCover
noncomputable section
namespace K34
open Real

structure Parameters where
  p : ℝ
  q : ℝ
  r : ℝ
  J : Fin 3 → Fin 3 → ℝ
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  hJ : ∀ i j, 0 < J i j

abbrev Wiring (ι : Type*) := Fin 3 → Fin 3 → Equiv.Perm ι
abbrev Spins (ι : Type*) := (Fin 3 → ι → Bool) × (Fin 3 → ι → Bool)

def base : Wiring Unit := fun _ _ => Equiv.refl _

variable {ι : Type*} (P : Parameters) (D : Wiring ι)

def load (x : Spins ι) (i : ι) : ℝ :=
  spin (x.1 0 i) + spin (x.1 1 i) + spin (x.1 2 i) +
  spin (x.2 0 i) + spin (x.2 1 i) + spin (x.2 2 i)

def localField (x : Spins ι) (i : ι) : ℝ :=
  P.p * spin (x.1 0 i) + P.q * spin (x.1 1 i) + P.r * spin (x.1 2 i)

variable [Fintype ι]

def residual (x : Spins ι) :=
  ∏ j, ∏ k, ∏ i, exp (P.J j k * spin (x.2 j i) * spin (x.1 k (D j k i)))

theorem residual_pos (x : Spins ι) : 0 < residual P D x := by
  apply Finset.prod_pos
  intro j _
  apply Finset.prod_pos
  intro k _
  exact Finset.prod_pos (fun _ _ => exp_pos _)

variable [DecidableEq ι] in
/-- The physical partition function, in real parts. The six other
fibres have common angle θ. The removed fibre has individual angles a. -/
def partition (θ : ℝ) (a : ι → ℝ) :=
  ∑ x : Spins ι, residual P D x * ∑ b : ι → Bool,
    (∏ i, exp (localField P x i * spin (b i))) *
      cos (θ * (∑ i, load x i) + ∑ i, a i * spin (b i))

def reduced (θ : ℝ) (d : ι) : Ensemble (Spins ι) where
  w x := residual P D x * ∏ i, (2*cosh (localField P x i))
  phase x := θ * (∑ i, load x i)
  i x := spin (x.1 0 d)
  j x := spin (x.1 1 d)
  k x := spin (x.1 2 d)
  pos x := mul_pos (residual_pos _ _ x)
    (Finset.prod_pos (fun _ _ => mul_pos (by norm_num) (cosh_pos _)))
  hi x := spin_cases _
  hj x := spin_cases _
  hk x := spin_cases _

theorem reduced_factor (θ : ℝ) (d : ι) (x : Spins ι) :
    (reduced P D θ d).w x = residual P D x * ∏ i,
      (2*scale P.p P.q P.r *
       (1+edge P.p P.q P.r*spin (x.1 1 i)*spin (x.1 2 i)) *
       (1+edge P.q P.r P.p*spin (x.1 2 i)*spin (x.1 0 i)) *
       (1+edge P.r P.p P.q*spin (x.1 0 i)*spin (x.1 1 i))) := by
  simp only [reduced]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold localField
  rw [star_triangle P.hp P.hq P.hr (spin_cases _) (spin_cases _) (spin_cases _)]
  simp only [mul_assoc]

variable [DecidableEq ι]

/-- The uniform partition function, with all angles equal. -/
def uniform (θ : ℝ) := partition P D θ (fun _ => θ)

def atOne (θ : ℝ) (d : ι) := partition P D θ (fun i => if d = i then θ else 0)

theorem one_eq (θ : ℝ) (d : ι) :
    atOne P D θ d = (reduced P D θ d).oneAngle P.p P.q P.r θ := by
  unfold atOne partition Ensemble.oneAngle
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul, Fintype.sum_ite_eq]
  rw [layer_sum]
  simp only [reduced,localField,mul_assoc]

theorem base_eq (θ : ℝ) :
    uniform P base θ = (reduced P base θ ()).oneAngle P.p P.q P.r θ := by
  rw [← one_eq]
  simp [uniform,atOne]

end K34
end
end StarCover
