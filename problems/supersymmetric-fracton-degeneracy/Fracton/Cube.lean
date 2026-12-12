import Fracton.PairPowers
import Fracton.Singlets
import Mathlib.Data.Real.Sqrt

/-!
The reduced cube. R represents three pairs of auxiliary c modes.
The normal form and the seven spectator modes are described in the paper.
-/

noncomputable section
namespace Fracton.Cube
open Module LinearMap Submodule Block

def nullities : ℕ → ℕ → ℤ
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | k+1, n+1 => nullities k (n+2) + (nullities k (n+1) +
      (nullities k (n+1) + nullities k n))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def Counts (R : Op V) (m : ℕ) : Prop := ∀ n, dim (ker (R^n)) = nullities m n

theorem Counts.extend {R : Op V} {m : ℕ} (h : Counts R m) : Counts (addPair R) (m+1) := by
  rintro (_|n)
  · rw [pow_zero]
    change dim (ker (LinearMap.id : Op (Quad V))) = 0
    rw [ker_id,dim_bot]
  · rw [nullity_step,h,h,h,nullities]

theorem base_counts : Counts (0 : Op ℂ) 0 := by
  rintro (_|n)
  · rw [pow_zero]
    change dim (ker (LinearMap.id : Op ℂ)) = 0
    rw [ker_id,dim_bot]
  · rw [zero_pow (Nat.succ_ne_zero _),ker_zero,dim_top]
    simp [size,nullities]

structure Stage (n : ℕ) where
  W : Type
  [norm : NormedAddCommGroup W]
  [ip : InnerProductSpace ℂ W]
  [finite : FiniteDimensional ℂ W]
  R : Op W
  counts : Counts R n
  relation : Relation R

attribute [instance] Stage.norm Stage.ip Stage.finite

def Stage.vacuum : Stage 0 where
  W := ℂ
  R := 0
  counts := base_counts
  relation := base_relation

def Stage.step {n : ℕ} (a : Stage n) : Stage (n+1) where
  W := Quad a.W
  R := addPair a.R
  counts := a.counts.extend
  relation := a.relation.extend

def three := Stage.vacuum.step.step.step

theorem three_pairs : Counts three.R 3 ∧ Relation three.R := ⟨three.counts,three.relation⟩

theorem kernel_three {R : Op V} (h : Counts R 3) (hr : Relation R) : dim (singlets R) = 14 := by
  rw [common_dimension hr,← pow_one R,h 1,pow_one,h 2]
  decide

theorem kernel_four {R : Op V} (h : Counts R 3) : dim (ker (addPair R)) = 126 := by
  simpa only [pow_one] using (h.extend 1).trans (show nullities 4 1 = 126 by decide)

/-- At zero coupling, the f annihilator multiplies the four-pair lowering operator. -/
def zeroForm (R : Op V) : Op (Duo (Quad V)) :=
  differential (addPair R) 0

theorem zero_count {R : Op V} (h : Counts R 3) :
    dim (ker (hamiltonian (zeroForm R))) = 252 := by
  have hn : ∀ x, zeroForm R (zeroForm R x) = 0 := by
    intro x
    apply duo_ext <;> simp [zeroForm]
  have he : range (zeroForm R) = (range (addPair R)).map embed := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y.snd,rfl⟩,by apply duo_ext <;> simp [zeroForm]⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨pair 0 y,by apply duo_ext <;> simp [zeroForm]⟩
  have hs : size (Duo (Quad V)) = size (Quad V × Quad V) :=
    congrArg Nat.cast (WithLp.linearEquiv 2 ℂ (Quad V × Quad V)).finrank_eq
  have hr := rank_null (addPair R)
  rw [kernel_four h] at hr
  unfold rk at hr
  rw [ground_count _ hn,count,rk,he,dim_map_inj _ _ embed_injective,hs,size_prod]
  omega

def root (g : ℝ) : ℝ := (Real.sqrt (1+4*g^2)-1)/2

theorem root_identity (g : ℝ) : g^2 = (root g)^2 + root g := by
  unfold root
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+4*g^2 by positivity)]

theorem root_pos {g : ℝ} (h : g ≠ 0) : 0 < root g := by
  unfold root
  nlinarith [Real.sqrt_nonneg (1+4*g^2),Real.sq_sqrt (show 0 ≤ 1+4*g^2 by positivity),
    sq_pos_of_ne_zero h]

theorem nonzero_count {g : ℝ} (hg : g ≠ 0) {R : Op V} (h : Counts R 3) (hr : Relation R) :
    dim (level (active g R) ((root g)^2)) = 28 := by
  rw [active_count (root_identity g) (root_pos hg),kernel_three h hr]
  norm_num

theorem nonzero_lower {g E : ℝ} (hg : g ≠ 0) {R : Op V} {x : Duo (Quad V)}
    (hx : x ∈ level (active g R) E) (hn : x ≠ 0) : (root g)^2 ≤ E :=
  (data (root_identity g) (root_pos hg) R).lower hx hn

theorem cube_energy (g : ℝ) : 8*(root g)^2 = 2*(Real.sqrt (1+4*g^2)-1)^2 := by
  unfold root
  ring

theorem zero_with_spectators {R : Op V} (h : Counts R 3) :
    2^7 * dim (ker (hamiltonian (zeroForm R))) = 32256 := by
  rw [zero_count h]
  norm_num

theorem nonzero_with_spectators {g : ℝ} (hg : g ≠ 0) {R : Op V}
    (h : Counts R 3) (hr : Relation R) :
    2^7 * dim (level (active g R) ((root g)^2)) = 3584 := by
  rw [nonzero_count hg h hr]
  norm_num

end Fracton.Cube
