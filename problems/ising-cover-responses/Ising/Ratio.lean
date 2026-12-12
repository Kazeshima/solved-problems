import Ising.Average

/-!
Comparison of partition functions. The coefficient from each nonempty
defect is nonnegative. It is independent of every edge off its support.
-/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} [Fintype V] [DecidableEq V]
  {G : Data V A} {D : Finset A} {p f : Func V}

def outside (G : Data V A) (D : Finset A) (f : Func V) : Prop :=
  ∀ x, (∃ a ∈ D, G.incident a x) → ∀ ρ y z, f (put ρ x y z) = f ρ

theorem avg_empty (H : Data (V × Bool) A) (f : Func V) : H.avg ∅ f = summation f := by
  simp [avg,weight,summation,fieldFactor]

theorem Marked.moment (hp : G.Marked D p) :
    (∀ k, Good k (summation p)) ∧ ∀ (H : Data (V × Bool) (A × Bool)) (B : Finset (A × Bool)),
    (∀ x, (∃ a ∈ D, G.incident a x) → ∀ i, H.free B (x,i)) →
    ∀ f, G.outside D f → H.avg B (p * f) = summation p * H.avg B f := by
  induction hp with
  | zero =>
    have hz : summation (0 : Func V) = 0 := by simp [summation]
    exact ⟨fun _ => hz.symm ▸ Good.zero, fun _ _ _ _ _ => by simp [hz,avg]⟩
  | add _ _ h1 h2 =>
    rw [sum_add_F]
    refine ⟨fun k => (h1.1 k).add (h2.1 k),?_⟩
    intro H B hb f hf
    rw [add_mul,avg_add,h1.2 H B hb f hf,h2.2 H B hb f hf,add_mul]
  | atom L hl d hd =>
    obtain ⟨r,hr,h⟩ := evaluate_marks (A:=A × Bool) L
    have hu := h (G.lift (fun _ => false)) ∅ (by simp [free]) 1 (by simp [localOutside])
    rw [mul_one,avg_one,empty_Z,mul_one,avg_empty] at hu
    have hsum : summation (fun ρ => c d * monomial L ρ) = c d * r := by
      rw [← hu, ← avg_empty (G.lift (fun _ => false)), ← avg_empty (G.lift (fun _ => false)), avg_scale]
    rw [hsum]
    refine ⟨fun k => (Good.const hd).mul (hr k),?_⟩
    intro H B hb f hf
    have hmul : (fun ρ => c d * monomial L ρ) * f = fun ρ => c d * (monomial L * f) ρ := by
      funext; simp only [Pi.mul_apply,mul_assoc]
    rw [hmul,avg_scale,h H B (fun x hx => hb x ((hl x).mp hx)) f
      (fun x hx => hf x ((hl x).mp hx)),mul_assoc]

variable [DecidableEq A] (G)
def cost (t : A → Bool) (F D : Finset A) : S := summation (G.edgePart t F D)

theorem cost_good (t : A → Bool) (F D : Finset A) (k : ℕ) :
    Good k (G.cost t F D) := (G.marked_edgePart t F D).moment.1 k

theorem mass (t : A → Bool) (F : Finset A) :
    G.Z F ^ 2 = (G.lift t).Z (both F) +
      ∑ D ∈ F.powerset.erase ∅, G.cost t F D * (G.lift t).Z (both (G.contact.far F D)) := by
  rw [G.Watanabe t F]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  have h := (G.marked_edgePart t F D).moment.2 (G.lift t) _
    (fun x hx => G.lift_free t F D hx) 1 (by simp [outside])
  rw [mul_one,avg_one] at h
  exact h

def defectRatio (t : A → Bool) (F D : Finset A) : S :=
  G.cost t F D * (G.lift t).ratio (both (G.contact.far F D)) (both F)

theorem defectRatio_good (t : A → Bool) (F D : Finset A) (k : ℕ) :
    Good k (G.defectRatio t F D) := by
  have sub : both (G.contact.far F D) ⊆ both F := by
    intro u hu
    exact mem_product.mpr ⟨G.contact.far_sub F D (mem_product.mp hu).1,(mem_product.mp hu).2⟩
  exact (G.cost_good t F D k).mul (((G.lift t).bounds k).ratio sub)

theorem quotient_expansion (t : A → Bool) (F : Finset A) :
    G.Z F ^ 2 * ((G.lift t).Z (both F))⁻¹ =
      1 + ∑ D ∈ F.powerset.erase ∅, G.defectRatio t F D := by
  rw [G.mass t F,add_mul,Z_inv,Finset.sum_mul]
  simp only [defectRatio,ratio,mul_assoc]

/-- LT′ for arbitrary double covers. -/
theorem LT' (t : A → Bool) (F : Finset A) (k : ℕ) :
    0 ≤ atN k (G.Z F ^ 2 * ((G.lift t).Z (both F))⁻¹) := by
  rw [G.quotient_expansion t F]
  exact (Good.one.add (Good.sum _ fun D _ => G.defectRatio_good t F D k)) k le_rfl

end Ising.Data
