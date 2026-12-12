import SmallCoupling.Morph
import SmallCoupling.Cut

/-! Two disjoint periodic blocks inside a larger CAR representation. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open ContinuousLinearMap

namespace Chain

variable {m n k : ℕ} [NeZero m] [NeZero n] (L : Chain k V)

/-- Read any injection of cells as a periodic chain in its own right. -/
def block (j : ZMod n ↪ ZMod k) : Chain n V where
  x i := L.x (j i)
  h i := L.h (j i)
  xx _ _ := L.xx _ _
  hh _ _ := L.hh _ _
  xh _ _ := L.xh _ _
  xd _ _ := by rw [L.xd]; simp
  hd _ _ := by rw [L.hd]; simp
  xhd _ _ := L.xhd _ _

def sites (j : ZMod n ↪ ZMod k) := Finset.univ.image j

theorem on_sites (j : ZMod n ↪ ZMod k) (i : ZMod n) : j i ∈ sites j :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem split_sites : Disjoint (sites (Cut.lhs m n)) (sites (Cut.rhs m n)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,_,h⟩ := Finset.mem_image.mp hj
  exact Cut.separate a b h.symm

theorem block_m (j : ZMod n ↪ ZMod k) (i : ZMod n ⊕ ZMod n) :
    L.Local (sites j) true ((L.block j).modes.m i) := by
  cases i with
  | inl a => exact .atom (on_sites j a) .x
  | inr a => exact .atom (on_sites j a) .edge

theorem block_Q (j : ZMod n ↪ ZMod k) (g : ℝ) :
    L.Local (sites j) true ((L.block j).Q g) := by
  have x (a : ZMod n) : L.Local (sites j) true ((L.block j).x a) :=
    .atom (on_sites j a) .x
  have h (a : ZMod n) : L.Local (sites j) true ((L.block j).h a) :=
    .atom (on_sites j a) .edge
  exact .add (.sum _ _ fun i _ => ((x i).mul (x (i+1))).mul (h i))
    (.smul _ (.sum _ _ fun i _ => x i))

theorem block_H (j : ZMod n ↪ ZMod k) (g : ℝ) :
    L.Local (sites j) false (H ((L.block j).Q g)) :=
  let d := L.block_Q j g
  (d.mul d.adj).add (d.adj.mul d)

theorem sum_H {j : ZMod m ↪ ZMod k} {l : ZMod n ↪ ZMod k}
    (d : Disjoint (sites j) (sites l)) (g : ℝ) :
    H ((L.block j).Q g + (L.block l).Q g) =
      H ((L.block j).Q g) + H ((L.block l).Q g) := by
  rw [H, star_add, ac_add_left, ac_add_right, ac_add_right,
    swap_odd.mp ((L.block_Q j g).swap (L.block_Q l g).adj d),
    swap_odd.mp ((L.block_Q l g).swap (L.block_Q j g).adj d.symm), zero_add, add_zero]
  rfl

theorem stable_H {j : ZMod m ↪ ZMod k} {l : ZMod n ↪ ZMod k}
    (d : Disjoint (sites j) (sites l)) (g e : ℝ) :
    (L.block l).modes.Stable (Module.End.eigenspace (H ((L.block j).Q g)).toLinearMap (e:ℂ)) := by
  intro i w hw
  have ja := L.block_H j g
  let a := H ((L.block j).Q g)
  have he : a w = (e:ℂ) • w := Module.End.mem_eigenspace_iff.mp hw
  have sub (b : Op V) (hb : L.Local (sites l) true b) :
      b w ∈ Module.End.eigenspace a.toLinearMap (e:ℂ) := by
    have r : a*b = b*a := by
      simpa only [Swaps, sign, Bool.false_and, Bool.false_eq_true, if_false, one_smul]
        using ja.swap hb d
    apply Module.End.mem_eigenspace_iff.mpr
    change (a*b) w = _
    rw [r, mul_apply, he, map_smul]
  exact ⟨sub _ (L.block_m l i), sub _ (L.block_m l i).adj⟩

theorem simultaneous {j : ZMod m ↪ ZMod k} {l : ZMod n ↪ ZMod k}
    (d : Disjoint (sites j) (sites l)) {g e f : ℝ}
    (h : Ground ((L.block j).Q g) e) (b : Ground ((L.block l).Q g) f) :
    ∃ w, w ≠ (0:V) ∧ H ((L.block j).Q g) w = (e:ℂ) • w ∧
      H ((L.block l).Q g) w = (f:ℂ) • w := by
  obtain ⟨v,hv,a⟩ := h.eigen
  obtain ⟨w,hw,z,t⟩ := (L.block l).into_space (L.block l) b _ (L.stable_H d g e)
    ⟨v, Module.End.mem_eigenspace_iff.mpr a,hv⟩
  exact ⟨w,z,Module.End.mem_eigenspace_iff.mp hw,t⟩

end Chain
end SmallCoupling
