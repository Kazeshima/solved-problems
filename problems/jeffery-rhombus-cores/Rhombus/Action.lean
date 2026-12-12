import Rhombus.Core

/-!
# The two symmetry groups

On right, upper, left and lower edge slots in cyclic order, a clockwise quarter
turn shifts the tuple one place to the left. Reflection across the horizontal
diagonal reverses the order and changes the endpoint used to read each angle.
-/

namespace Rhombus
open Finset DihedralGroup

abbrev Core (n k : ℕ) := { p // p ∈ cores n k }

def spin (i : ℕ) (p : Quad) : Quad :=
  match i with
  | 0 => p
  | 1 => ((p.1.2,p.2.1),(p.2.2,p.1.1))
  | 2 => (p.2,p.1)
  | _ => ((p.2.2,p.1.1),(p.1.2,p.2.1))

def rev (n : ℕ) (p : Quad) : Quad :=
  ((n - p.2.2, n - p.2.1), (n - p.1.2, n - p.1.1))

/-- The order-eight action is used on squares. -/
def squareMap (n : ℕ) : DihedralGroup 4 → Quad → Quad
  | .r i => spin i.val
  | .sr i => fun p => rev n (spin i.val p)

/-- The order-four subgroup acts on every rhombus. -/
def smallMap (n : ℕ) : DihedralGroup 2 → Quad → Quad
  | .r i => spin (2 * i.val)
  | .sr i => fun p => rev n (spin (2 * i.val) p)

private def twice (n : ℕ) (p : Quad) : Quad :=
  ((n - (n - p.1.1), n - (n - p.1.2)), (n - (n - p.2.1), n - (n - p.2.2)))

private theorem twice_eq {n k : ℕ} {p : Quad} (hp : p ∈ cores n k) : twice n p = p := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp [twice] at hp ⊢
  omega

private theorem rev_mem {n k : ℕ} {p : Quad} (h : p ∈ cores n k) :
    rev n p ∈ cores n k := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp [rev] at h ⊢
  omega

private theorem smallMap_mem {n k : ℕ} {p : Quad} (g : DihedralGroup 2)
    (h : p ∈ cores n k) : smallMap n g p ∈ cores n k := by
  have hs : ∀ i : ZMod 2, spin (2 * i.val) p ∈ cores n k := by
    intro i
    fin_cases i
    · exact h
    · rcases p with ⟨⟨a,b⟩,c,d⟩
      change ((c,d),(a,b)) ∈ cores n k
      simp at h ⊢
      omega
  cases g with
  | r i => exact hs i
  | sr i => exact rev_mem (hs i)

private theorem squareMap_mem {k : ℕ} {p : Quad} (g : DihedralGroup 4)
    (h : p ∈ cores (2*k) k) : squareMap (2*k) g p ∈ cores (2*k) k := by
  have hs : ∀ i : ZMod 4, spin i.val p ∈ cores (2*k) k := by
    intro i
    rcases p with ⟨⟨a,b⟩,c,d⟩
    fin_cases i
    · exact h
    · change ((b,c),(d,a)) ∈ cores (2*k) k
      simp at h ⊢
      omega
    · change ((c,d),(a,b)) ∈ cores (2*k) k
      simp at h ⊢
      omega
    · change ((d,a),(b,c)) ∈ cores (2*k) k
      simp at h ⊢
      omega
  cases g with
  | r i => exact hs i
  | sr i => exact rev_mem (hs i)

instance smallAction (n k : ℕ) : MulAction (DihedralGroup 2) (Core n k) where
  smul g p := ⟨smallMap n g p.val, smallMap_mem g p.property⟩
  one_smul _ := rfl
  mul_smul := by
    rintro (i|i) (j|j) ⟨p,hp⟩ <;> apply Subtype.ext
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · refine Eq.trans (congrArg (spin (2 * (j-i).val)) (twice_eq hp).symm) ?_
      fin_cases i <;> fin_cases j <;> rfl

instance squareAction (k : ℕ) : MulAction (DihedralGroup 4) (Core (2*k) k) where
  smul g p := ⟨squareMap (2*k) g p.val, squareMap_mem g p.property⟩
  one_smul _ := rfl
  mul_smul := by
    rintro (i|i) (j|j) ⟨p,hp⟩ <;> apply Subtype.ext
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · refine Eq.trans (congrArg (spin (j-i).val) (twice_eq hp).symm) ?_
      fin_cases i <;> fin_cases j <;> rfl

/-- Orbit count for the subgroup preserving each diagonal. -/
noncomputable def smallCount (n k : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (DihedralGroup 2) (Core n k)))

/-- Orbit count for a square with the full symmetry group. -/
noncomputable def squareCount (k : ℕ) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (DihedralGroup 4) (Core (2*k) k)))

/-- OEIS A233331 in the tile-index model. For a fixed `k ≥ 1` we put zeros before row `2*k`. -/
noncomputable def count (n k : ℕ) : ℕ :=
  if n < 2*k then 0 else if n = 2*k then squareCount k else smallCount n k

end Rhombus
