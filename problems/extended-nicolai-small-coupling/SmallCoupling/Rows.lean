import SmallCoupling.Arc
import SmallCoupling.Local

/-! Extensive anticommutator bounds and the growth of a commutator. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

omit [CompleteSpace V] in
theorem norm_sum_card {ι : Type} (s : Finset ι) (f : ι → Op V) {b : ℝ} {m : ℕ}
    (hb : 0 ≤ b) (hs : s.card ≤ m) (h : ∀ i, ‖f i‖ ≤ b) :
    ‖∑ i ∈ s, f i‖ ≤ m*b := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (s := s) (f := fun i => ‖f i‖) (g := fun _ => b)
    (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb

omit [CompleteSpace V] in
theorem norm_comm {a b : Op V} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖comm a b‖ ≤ 2*x*y := by
  have h := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have k := mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb)
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_mul_le a b).trans h)
    ((norm_mul_le b a).trans k)).trans_eq (by ring))

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

/-- A sum of local densities of fixed parity. The two radii are measured
in cells and may cross the periodic boundary. -/
structure Bound (p : Bool) (a : Op V) (l r : ℕ) (b : ℝ) where
  piece : ZMod n → Op V
  eq : a = ∑ i, piece i
  scope : ∀ i, L.Local (arc i l r) p (piece i)
  norm : ∀ i, ‖piece i‖ ≤ b
  nonneg : 0 ≤ b

namespace Bound

variable {L} {a d : Op V} {l r u v : ℕ} {x y : ℝ}

/-- The bound on a sum of odd densities costs only a square root of the
volume. At most twice the diameter plus one cells intersect a given term. -/
theorem ac_norm (A : L.Bound true a l r x) :
    ‖ac a (star a)‖ ≤ (n:ℝ) * ((↑(l+r+(r+l)+1):ℝ) * (2*x*x)) := by
  rw [A.eq, star_sum, ac_sum_left]
  refine norm_sum_card _ _ (by have := A.nonneg; positivity)
    (by simp [ZMod.card]) fun i => ?_
  rw [ac_sum_right]
  let f := fun j => ac (A.piece i) (star (A.piece j))
  have red : ∑ j ∈ arc i (l+r) (r+l), f j = ∑ j, f j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    exact swap_odd.mp ((A.scope i).swap (A.scope j).adj (arc_apart hj))
  change ‖∑ j, f j‖ ≤ _
  rw [← red]
  refine norm_sum_card _ _ (by have := A.nonneg; positivity) arc_card fun j => ?_
  have h : ‖star (A.piece j)‖ ≤ x := by rw [star_norm]; exact A.norm j
  have w := mul_le_mul (A.norm i) h (norm_nonneg _) A.nonneg
  have z := mul_le_mul h (A.norm i) (norm_nonneg _) A.nonneg
  unfold f ac
  exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans w)
    ((norm_mul_le _ _).trans z)).trans_eq (by ring))

theorem estimate (A : L.Bound true a l r x) :
    ‖a‖ ≤ Real.sqrt ((n:ℝ) * ((↑(l+r+(r+l)+1):ℝ) * (2*x*x))) :=
  (norm_odd _).trans (Real.sqrt_le_sqrt A.ac_norm)

def bracket (A : L.Bound true a l r x) (B : L.Bound false d u v y) :
    L.Bound true (comm a d) (l+v+u) (r+u+v)
      ((↑(l+v+(r+u)+1):ℝ) * (2*x*y)) where
  piece i := ∑ j ∈ arc i (l+v) (r+u), comm (A.piece i) (B.piece j)
  eq := by
    conv_lhs => rw [A.eq, B.eq, comm_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comm_sum_right]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    exact swap_even.mp ((A.scope i).swap (B.scope j) (arc_apart hj))
  scope i := by
    refine Local.sum _ _ fun j hj => ?_
    have h := (A.scope i).mono (arc_mono
      (show l ≤ l+v+u by omega) (show r ≤ r+u+v by omega))
    have k := (B.scope j).mono (arc_extend hj)
    exact (h.mul k).sub (k.mul h)
  norm i := norm_sum_card _ _ (by have := A.nonneg; have := B.nonneg; positivity)
    arc_card (fun j => norm_comm (A.norm _) (B.norm j))
  nonneg := by have := A.nonneg; have := B.nonneg; positivity

end Bound
end Chain
end SmallCoupling
