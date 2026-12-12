import Rhombus.Patches
import Rhombus.Fixed

/-!
# Burnside counts of the decorated orbits

For each symmetry the fixed set is a disjoint union of fibers, one over
each fixed core. This separates the geometric permutation of the four sectors
from counting the lists filling them.
-/

namespace Rhombus.Corona
open Finset DihedralGroup MulAction
noncomputable section

def fiber (n k : ℕ) (f : Fill → Fill) (p : Quad) : Finset Fill :=
  (fills n k p).filter fun w => f w = w

def fixedPatches (n k : ℕ) (f : Quad → Quad) (g : Fill → Fill) : ℕ :=
  ∑ p ∈ fixed n k f, (fiber n k g p).card

private theorem fixed_count {n k d : ℕ} [MulAction (DihedralGroup d) (Configuration n k)]
    (a : DihedralGroup d) (f : Quad → Quad) (g : Fill → Fill)
    (ha : ∀ z : Configuration n k, (a • z).val = (⟨f z.val.1,g z.val.2⟩ : Patch)) :
    Nat.card (fixedBy (Configuration n k) a) = fixedPatches n k f g := by
  let S : Finset Patch := (fixed n k f).sigma (fiber n k g)
  have he (z : Configuration n k) : z.val ∈ S ↔ a • z = z := by
    obtain ⟨hp, hw⟩ := mem_sigma.mp z.property
    rw [Subtype.ext_iff, ha]
    constructor
    · intro h
      obtain ⟨hc, hf⟩ := mem_sigma.mp h
      exact congrArg₂ (fun p w => (⟨p,w⟩ : Patch))
        (mem_filter.mp hc).2 (mem_filter.mp hf).2
    · intro h
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hp,congrArg (fun z : Patch => z.1) h⟩,
        mem_filter.mpr ⟨hw,congrArg (fun z : Patch => z.2) h⟩⟩
  have hs : S ⊆ patches n k := by
    intro z h
    obtain ⟨hc, hw⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp hw).1⟩
  let e : (fixedBy (Configuration n k) a) ≃ { z // z ∈ S } := {
    toFun := fun z => ⟨z.val.val, (he z.val).mpr z.property⟩
    invFun := fun z => ⟨⟨z.val,hs z.property⟩,(he _).mp z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_sigma _ _

private theorem burnside {n k d : ℕ} [NeZero d] [MulAction (DihedralGroup d) (Configuration n k)]
    (f : DihedralGroup d → Quad → Quad) (g : DihedralGroup d → Fill → Fill)
    (ha : ∀ a (z : Configuration n k), (a • z).val = (⟨f a z.val.1,g a z.val.2⟩ : Patch)) :
    (∑ a, fixedPatches n k (f a) (g a)) =
      Nat.card (Quotient (orbitRel (DihedralGroup d) (Configuration n k))) * (2*d) := by
  classical
  letI : Fintype (Quotient (orbitRel (DihedralGroup d) (Configuration n k))) := Fintype.ofFinite _
  letI (a : DihedralGroup d) : Fintype (fixedBy (Configuration n k) a) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (DihedralGroup d) (Configuration n k)
  simp only [← Nat.card_eq_fintype_card, DihedralGroup.nat_card] at h
  rw [← h]
  exact sum_congr rfl fun a _ => (fixed_count a (f a) (g a) (ha a)).symm

def rotations (n k i : ℕ) : ℕ := fixedPatches n k (spin i) (shift i)

def reflections (n k i : ℕ) : ℕ :=
  fixedPatches n k (fun p => rev n (spin i p)) (fun w => mirror (shift i w))

theorem identity_fixed (n k : ℕ) : rotations n k 0 = (patches n k).card := by
  unfold rotations fixedPatches
  rw [fixed_identity,patches,card_sigma]
  simp [fiber,shift]

theorem small_burnside (n k : ℕ) :
    (patches n k).card + rotations n k 2 + reflections n k 0 + reflections n k 2 =
      smallOrbits n k * 4 := by
  have h := burnside (n := n) (k := k) (smallMap n) move2 (fun _ _ => rfl)
  have he : (univ : Finset (DihedralGroup 2)) = {r 0, r 1, sr 0, sr 1} := by decide
  rw [he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton] at h
  change rotations n k 0 + (rotations n k 2 + (reflections n k 0 + reflections n k 2)) =
    smallOrbits n k * 4 at h
  simpa only [identity_fixed, add_assoc] using h

theorem square_burnside (k : ℕ) :
    smallOrbits (2*k) k * 4 + rotations (2*k) k 1 + rotations (2*k) k 3 +
      reflections (2*k) k 1 + reflections (2*k) k 3 = squareOrbits k * 8 := by
  have h := burnside (n := 2*k) (k := k) (squareMap (2*k)) move4 (fun _ _ => rfl)
  have he : (univ : Finset (DihedralGroup 4)) =
    {r 0, r 2, sr 0, sr 2, r 1, r 3, sr 1, sr 3} := by decide
  rw [he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton] at h
  change rotations (2*k) k 0 + (rotations (2*k) k 2 + (reflections (2*k) k 0 +
    (reflections (2*k) k 2 + (rotations (2*k) k 1 + (rotations (2*k) k 3 +
      (reflections (2*k) k 1 + reflections (2*k) k 3)))))) = squareOrbits k * 8 at h
  rw [identity_fixed] at h
  have hs := small_burnside (2*k) k
  omega

end
end Rhombus.Corona
