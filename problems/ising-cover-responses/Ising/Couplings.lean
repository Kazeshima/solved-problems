import Ising.Transfer

/-! Compare different values of the edge parameters. -/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} (G H : Data V A)

structure Stronger : Prop where
  left : G.left = H.left
  right : G.right = H.right
  cost : ∀ a, H.b a ≤ G.b a

def parallel (h : G.Stronger H) : Data V (A × Bool) where
  left z := G.left z.1
  right z := G.right z.1
  b z := if z.2 then G.b z.1 else H.b z.1 / G.b z.1
  pos z := by split; exact G.pos _; exact div_nonneg (H.pos _) (G.pos _)
  le z := by
    split
    · exact G.le _
    rcases (G.pos z.1).eq_or_lt with he|he
    · rw [← he,div_zero]; exact zero_le_one
    · exact (div_le_iff₀ he).mpr (by rw [one_mul]; exact h.cost _)

theorem parallel_edge (h : G.Stronger H) (a : A) (σ : Spin V) :
    (G.parallel H h).edge (a,true) σ * (G.parallel H h).edge (a,false) σ = H.edge a σ := by
  simp only [edge,parallel,Bool.false_eq_true,↓reduceIte,h.left,h.right]
  split
  · rw [one_mul]
  rw [← map_mul]
  congr 1
  rcases (G.pos a).eq_or_lt with he|he
  · exact (by rw [← he,zero_mul]; exact le_antisymm (H.pos a) ((h.cost a).trans he.ge))
  exact mul_div_cancel₀ _ he.ne'

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem parallel_base (h : G.Stronger H) (F : Finset A) (σ : Spin V) :
    (G.parallel H h).weight (F ×ˢ ({true} : Finset Bool)) σ = G.weight F σ := by
  rw [weight,weight,prod_product]
  simp [edge,parallel]

omit [DecidableEq V] in
theorem parallel_full (h : G.Stronger H) (F : Finset A) (σ : Spin V) :
    (G.parallel H h).weight (both F) σ = H.weight F σ := by
  rw [weight,weight,both,prod_product]
  simp only [Fintype.prod_bool,parallel_edge]

/-- Every rooted coefficient is increasing in every nonnegative coupling.
The parameter b=exp(-2J) moves in the opposite direction. -/
theorem q_couplings (h : G.Stronger H) (F : Finset A) (x : V) (k : ℕ) :
    G.q F x k ≤ H.q F x k := by
  have hs : F ×ˢ ({true} : Finset Bool) ⊆ both F :=
    fun _ hu => mem_product.mpr ⟨(mem_product.mp hu).1,mem_univ _⟩
  have hh := (G.parallel H h).q_mono hs x k
  simpa only [q,g,Z,M,parallel_base,parallel_full] using hh

end Ising.Data
