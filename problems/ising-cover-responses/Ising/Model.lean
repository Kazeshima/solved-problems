import Ising.Series

/-!
The normalized ferromagnetic Ising measure, over real formal power series.
An edge with cost b=e^(-2J) contributes b for opposite spins and 1 for like
spins. Edge sets are finite sets of labels, so parallel edges are allowed.
-/
noncomputable section
namespace Ising
open PowerSeries

structure Data (V A : Type*) where
  left : A → V
  right : A → V
  b : A → ℝ
  pos : ∀ a, 0 ≤ b a
  le : ∀ a, b a ≤ 1

abbrev Spin (V : Type*) := V → Bool
def sign : Bool → S
  | true => 1
  | false => -1

def site (t : Bool) : S := c (1/2) * (1 + sign t * s)
@[simp] theorem site_t : ct (site true) = 1 := by
  simp only [site, sign, map_mul, map_one, map_add, ct_s]
  rw [show ct (c (1/2)) = (1/2) by simp [ct,c]]
  norm_num
@[simp] theorem site_f : ct (site false) = 0 := by
  simp only [site, sign, map_mul, map_one, map_add, map_neg, ct_s]
  ring

@[simp] theorem half_twice : c (1/2) * 2 = 1 := by
  rw [show (2 : S) = c (1+1) by rw [map_add,map_one]; ring, ← map_mul]
  norm_num
@[simp] theorem site_sum : site true + site false = 1 := by
  simp only [site, sign, one_mul, neg_one_mul]
  linear_combination half_twice
theorem site_diff : site true - site false = s := by
  simp only [site, sign, one_mul, neg_one_mul]
  linear_combination s * half_twice
theorem site_mul : site true * site false = c (1/4) * W := by
  have hc : c (1/4) = c (1/2) * c (1/2) := by
    rw [← map_mul]; norm_num
  simp only [site, sign, one_mul, neg_one_mul, hc]
  linear_combination -(c (1/2) ^ 2) * s_sq

theorem E_site (t : Bool) : E (site t) = site t * (1 - sign t * s⁻¹) := by
  have h : s - s⁻¹ = - W * s⁻¹ := by
    calc
      _ = (s*s - 1) * s⁻¹ := by rw [sub_mul, mul_assoc,s_inv,one_mul,mul_one]
      _ = _ := by rw [s_sq]; ring
  have h₁ : E 1 = 0 := by simp [E]
  cases t
  · rw [site, sign, neg_one_mul, ← sub_eq_add_neg, E_mul, E_const, E_sub, h₁, E_s, ← h]
    linear_combination c (1/2) * s_inv
  · rw [site, sign, one_mul, E_mul, E_const, E_add, h₁, E_s, ← h]
    linear_combination c (1/2) * s_inv

variable {V A : Type*} [DecidableEq V] [Fintype V]
namespace Data
variable (G : Data V A)
def edge (a : A) (σ : Spin V) : S :=
  if σ (G.left a) = σ (G.right a) then 1 else c (G.b a)
def weight (F : Finset A) (σ : Spin V) : S :=
  (∏ x, site (σ x)) * ∏ a ∈ F, G.edge a σ

def Z (F : Finset A) : S := ∑ σ, G.weight F σ
def M (F : Finset A) (x : V) : S := ∑ σ, G.weight F σ * sign (σ x)
def g (F : Finset A) (x : V) : S := (G.Z F)⁻¹ * (G.M F x * s⁻¹)
def q (F : Finset A) (x : V) (k : ℕ) : ℝ := atN k (G.g F x)
def ratio (F B : Finset A) : S := G.Z F * (G.Z B)⁻¹

variable {G} {a : A} {F B : Finset A}
omit [DecidableEq V] in
theorem weight_insert [DecidableEq A] (ha : a ∉ F) (σ : Spin V) :
    G.weight (insert a F) σ = G.weight F σ * G.edge a σ := by
  rw [weight, weight, Finset.prod_insert ha]
  ring

omit [DecidableEq V] in
theorem ct_weight (σ : Spin V) :
    ct (G.weight F σ) = if σ = fun _ => true then 1 else 0 := by
  rw [weight, map_mul, map_prod]
  split
  next h => subst σ; simp [edge]
  next h =>
    obtain ⟨x,hx⟩ : ∃ x, σ x ≠ true := by
      by_contra! h'
      exact h (funext h')
    have : σ x = false := Bool.eq_false_iff.mpr hx
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by rw [this,site_f]), zero_mul]

@[simp] theorem ct_Z (G : Data V A) (F : Finset A) : ct (G.Z F) = 1 := by
  simp only [Z, map_sum, ct_weight]
  simp
@[simp] theorem ct_M (G : Data V A) (F : Finset A) (x : V) : ct (G.M F x) = 1 := by
  simp only [M, map_sum, map_mul, ct_weight, ite_mul, one_mul, zero_mul]
  simp [sign]
@[simp] theorem ct_inv (f : S) : ct f⁻¹ = (ct f)⁻¹ := constantCoeff_inv _
@[simp] theorem ct_g (G : Data V A) (F : Finset A) (x : V) : ct (G.g F x) = 1 := by
  simp only [g, map_mul, ct_inv, ct_Z, ct_M, ct_s, inv_one, mul_one]
@[simp] theorem ct_ratio (G : Data V A) (F B : Finset A) : ct (G.ratio F B) = 1 := by
  simp only [ratio, map_mul, ct_inv, ct_Z, inv_one, one_mul]
@[simp] theorem Z_inv (G : Data V A) (F : Finset A) : G.Z F * (G.Z F)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [show constantCoeff ℝ (G.Z F) = 1 from ct_Z G F]; exact one_ne_zero)
@[simp] theorem inv_Z (G : Data V A) (F : Finset A) : (G.Z F)⁻¹ * G.Z F = 1 := by
  rw [mul_comm, Z_inv]
theorem Z_g (G : Data V A) (F : Finset A) (x : V) :
    G.Z F * G.g F x = G.M F x * s⁻¹ := by rw [g, ← mul_assoc, Z_inv, one_mul]

omit [Fintype V] in
private theorem E_sites (σ : Spin V) (T : Finset V) :
    E (∏ x ∈ T, site (σ x)) =
      (∏ x ∈ T, site (σ x)) * ∑ x ∈ T, (1 - sign (σ x) * s⁻¹) := by
  induction T using Finset.induction_on with
  | empty => simp [E]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, E_mul, ih, E_site]
    ring
omit [DecidableEq V] [Fintype V] in
private theorem E_edges (G : Data V A) (σ : Spin V) (F : Finset A) :
    E (∏ a ∈ F, G.edge a σ) = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [E]
  | @insert e F he ih =>
    have h : E (G.edge e σ) = 0 := by unfold edge; split; simp [E]; exact E_const _
    rw [Finset.prod_insert he, E_mul, ih, h, zero_mul, mul_zero, zero_add]
theorem E_weight (G : Data V A) (σ : Spin V) (F : Finset A) :
    E (G.weight F σ) = G.weight F σ * ∑ x, (1 - sign (σ x) * s⁻¹) := by
  rw [weight, E_mul, E_edges, E_sites]
  ring

theorem E_Z (G : Data V A) (F : Finset A) :
    E (G.Z F) = G.Z F * ∑ x, (1 - G.g F x) := by
  conv => lhs; rw [Z, E_sum]
  simp_rw [E_weight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_sub, mul_one, Z_g, Z, M, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- Deletion ratios depend on a sum of rooted responses, with no division by w. -/
theorem E_ratio (G : Data V A) (F B : Finset A) :
    E (G.ratio F B) = G.ratio F B * ∑ x, (G.g B x - G.g F x) := by
  have he : E (G.Z B)⁻¹ = -(G.Z B)⁻¹ * ∑ x, (1 - G.g B x) := by
    rw [E_inv, E_Z]
    calc
      _ = -((G.Z B)⁻¹ * G.Z B) * (G.Z B)⁻¹ * ∑ x, (1 - G.g B x) := by ring
      _ = _ := by rw [inv_Z]; ring
  have hsum : ∑ x, (G.g B x - G.g F x) =
      (∑ x, (1 - G.g F x)) - ∑ x, (1 - G.g B x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ratio, E_mul, he, E_Z, hsum]
  ring

theorem good_ratio {k : ℕ} (h : ∀ x, Good k (G.g B x - G.g F x)) :
    Good k (G.ratio F B) := by
  apply good_of_E (G.E_ratio F B)
  · rw [ct_ratio]; exact zero_le_one
  · simp only [map_sum, map_sub, ct_g, sub_self, Finset.sum_const_zero]
  · exact Good.sum _ fun x _ => h x
end Data
end Ising
