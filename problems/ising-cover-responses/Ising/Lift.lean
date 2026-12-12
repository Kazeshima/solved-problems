import Ising.Components
import Ising.Bounds

/-!
A signing specifies the two matchings above each edge. We work
on the genuine lifted vertex and edge sets. Loops are harmless for
the monotonicity lemmas, but a loopless base is assumed in the paper.
-/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} (G : Data V A)

def incident (a : A) (v : V) : Prop := G.left a = v ∨ G.right a = v

def contact : Contact A where
  hit e f := ∃ x, G.incident e x ∧ G.incident f x
  self e := ⟨G.left e,Or.inl rfl,Or.inl rfl⟩
  swap := by
    rintro e f ⟨x,h1,h2⟩
    exact ⟨x,h2,h1⟩

def lift (t : A → Bool) : Data (V × Bool) (A × Bool) where
  left a := (G.left a.1, a.2)
  right a := (G.right a.1, if t a.1 then !a.2 else a.2)
  b a := G.b a.1
  pos a := G.pos a.1
  le a := G.le a.1

abbrev both (F : Finset A) : Finset (A × Bool) := F ×ˢ univ
abbrev Pairing (V : Type*) := Spin (V × Bool)
abbrev Func (V : Type*) := Pairing V → S

def side (i : Bool) (ρ : Pairing V) : Spin V := fun x => ρ (x,i)
def join : Spin V × Spin V ≃ Pairing V where
  toFun p v := if v.2 then p.1 v.1 else p.2 v.1
  invFun ρ := (side true ρ,side false ρ)
  left_inv := by intro p; rfl
  right_inv := by intro ρ; funext i; rcases i with ⟨x,_|_⟩ <;> rfl

def monomial (L : List V) : Func V := fun ρ => marks L (side true ρ) (side false ρ)
def bond (t : A → Bool) (a : A) : Func V := fun ρ =>
  (G.lift t).edge (a,true) ρ * (G.lift t).edge (a,false) ρ

@[simp] theorem monomial_append (L D : List V) :
    monomial (L ++ D) = monomial L * monomial D := by
  funext ρ
  simp [monomial,marks]

variable [Fintype V] [DecidableEq V]
def fieldFactor : Func V := fun ρ => ∏ x, site (ρ x)
def summation (f : Func V) : S := ∑ ρ, fieldFactor ρ * f ρ

omit [DecidableEq V] in
theorem lift_weight (t : A → Bool) (F : Finset A) (ρ : Pairing V) :
    (G.lift t).weight (both F) ρ = fieldFactor ρ * (∏ a ∈ F, G.bond t a) ρ := by
  simp only [weight, both, Finset.prod_product, Fintype.prod_bool, fieldFactor,
    Finset.prod_apply, bond]
theorem lift_Z (t : A → Bool) (F : Finset A) :
    (G.lift t).Z (both F) = summation (∏ a ∈ F, G.bond t a) := by
  simp only [Z, lift_weight, summation]

omit [DecidableEq V] in
theorem trivial_weight (F : Finset A) (σ τ : Spin V) :
    (G.lift (fun _ => false)).weight (both F) (join (σ,τ)) =
      G.weight F σ * G.weight F τ := by
  rw [lift_weight]
  simp only [fieldFactor, Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_apply,
    bond, weight, edge, join, lift, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  simp only [Finset.prod_mul_distrib]
  ring

theorem trivial_Z (F : Finset A) :
    (G.lift (fun _ => false)).Z (both F) = G.Z F ^ 2 := by
  symm
  rw [pow_two, Z, Finset.sum_mul_sum, ← Fintype.sum_prod_type
    (fun p : Spin V × Spin V => G.weight F p.1 * G.weight F p.2)]
  exact Fintype.sum_equiv join _ _ fun p => (G.trivial_weight F p.1 p.2).symm

theorem summation_mul (t : A → Bool) (F : Finset A) (f : Func V) :
    summation (f * ∏ a ∈ F, G.bond t a) =
      ∑ ρ, (G.lift t).weight (both F) ρ * f ρ := by
  apply Finset.sum_congr rfl
  intro ρ _
  rw [lift_weight,Pi.mul_apply]
  ring

theorem sum_add_F (f g : Func V) : summation (f+g) = summation f + summation g := by
  simp [summation,mul_add,Finset.sum_add_distrib]
theorem sum_all_F {ι : Type*} (D : Finset ι) (f : ι → Func V) :
    summation (∑ i ∈ D, f i) = ∑ i ∈ D, summation (f i) := by
  simp only [summation, Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem empty_Z (G : Data V A) : G.Z ∅ = 1 := by
  simp only [Z, weight, prod_empty, mul_one]
  rw [← Fintype.prod_sum (fun (_ : V) (x : Bool) => site x)]
  simp [Fintype.sum_bool, site_sum]

omit [Fintype V] [DecidableEq V] in
theorem lift_free (t : A → Bool) (F D : Finset A) {x : V}
    (h : ∃ a ∈ D, G.incident a x) (i : Bool) :
    (G.lift t).free (both (G.contact.far F D)) (x,i) := by
  obtain ⟨a,ha,hx⟩ := h
  rintro ⟨b,j⟩ hb
  have nh := (G.contact.mem_far.mp (mem_product.mp hb).1).2 a ha
  exact ⟨fun h => nh ⟨x,hx,Or.inl (congrArg Prod.fst h)⟩,
    fun h => nh ⟨x,hx,Or.inr (congrArg Prod.fst h)⟩⟩

end Ising.Data
