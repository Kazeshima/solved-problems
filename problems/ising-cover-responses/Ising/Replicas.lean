import Ising.Model

/-!
Two replicas. A disagreement mark at a vertex t contributes
q_t = (σ_t-τ_t)/2. A single agreement mark contributes p_v = (σ_v+τ_v)/2.
-/
noncomputable section
namespace Ising
open PowerSeries

def dis (a b : Bool) : S := if a = b then 0 else sign a
def agr (a b : Bool) : S := if a = b then sign a else 0
@[simp] theorem dis_self (a : Bool) : dis a a = 0 := if_pos rfl
theorem dis_neg (a b : Bool) : dis a b = -dis b a := by
  cases a <;> cases b <;> simp [dis,sign]
theorem agr_add (a b : Bool) : agr a b + agr a b = sign a + sign b := by
  cases a <;> cases b <;> simp [agr,sign]
theorem dis_cube (a b : Bool) : (dis a b)^3 = dis a b := by
  cases a <;> cases b <;> simp [dis,sign]
  ring

variable {V A : Type*}

def marks (L : List V) (σ τ : Spin V) : S :=
  (L.map fun x => dis (σ x) (τ x)).prod
@[simp] theorem marks_nil (σ τ : Spin V) : marks [] σ τ = 1 := rfl
@[simp] theorem marks_cons (x : V) (L : List V) (σ τ : Spin V) :
    marks (x::L) σ τ = dis (σ x) (τ x) * marks L σ τ := rfl
theorem marks_consistent {x : V} {L : List V} (hx : x ∈ L) (σ τ : Spin V) (h : σ x = τ x) :
    marks L σ τ = 0 := by
  induction L with
  | nil => simp at hx
  | cons y l ih =>
    rw [marks_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [h, dis_self, zero_mul]
    rw [ih hx, mul_zero]

namespace Data
variable (G : Data V A) [DecidableEq V] [Fintype V]

def pair (F : Finset A) (L : List V) (v : V) : S :=
  ∑ σ, ∑ τ, G.weight F σ * G.weight F τ * marks L σ τ * agr (σ v) (τ v)

theorem two_ne : (2 : S) ≠ 0 := by
  intro hzero
  rw [show (2 : S) = 1+1 by ring] at hzero
  have := congrArg ct hzero
  rw [map_add, map_one, map_zero] at this
  norm_num at this

theorem pair_nil (F : Finset A) (v : V) :
    G.pair F [] v = G.Z F * G.M F v := by
  apply mul_left_cancel₀ two_ne
  rw [two_mul, two_mul (G.Z F * _)]
  conv => rhs; arg 2; rw [mul_comm]
  unfold pair Z M
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, marks_nil]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  linear_combination G.weight F σ * G.weight F τ * agr_add (σ v) (τ v)

def free (F : Finset A) (x : V) : Prop :=
  ∀ a ∈ F, G.left a ≠ x ∧ G.right a ≠ x

theorem weight_update {F : Finset A} {x : V} (hx : G.free F x) (σ : Spin V) (t : Bool) :
    G.weight F (Function.update σ x t) =
      site t * ((∏ y ∈ Finset.univ.erase x, site (σ y)) * ∏ a ∈ F, G.edge a σ) := by
  rw [weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self, mul_assoc]
  congr 2
  · exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · exact Finset.prod_congr rfl fun a ha => by
      unfold edge
      rw [Function.update_of_ne (hx a ha).1, Function.update_of_ne (hx a ha).2]

def flipAt (x : V) : Spin V ≃ Spin V :=
  Function.Involutive.toPerm
    (fun σ => Function.update σ x (!(σ x)))
    (by intro σ; simp)

theorem resample {F : Finset A} {x : V} (hx : G.free F x) (f : Spin V → S) :
    (∑ σ, G.weight F σ * f σ) =
    ∑ σ, G.weight F σ * (∑ z, site z * f (Function.update σ x z)) := by
  let g (σ : Spin V) := G.weight F σ * site (!(σ x)) * f σ
  have h : (∑ σ, g σ) = ∑ σ, G.weight F σ * site (!(σ x)) * f (flipAt x σ) := by
    refine Fintype.sum_equiv (flipAt x) _ _ ?_
    intro σ
    have hh : flipAt x (flipAt x σ) = σ := by
      change Function.update (Function.update σ x (!(σ x))) x
        (!(Function.update σ x (!(σ x)) x)) = σ
      simp
    rw [hh]
    have hw : G.weight F σ =
      site (σ x) * ((∏ y ∈ Finset.univ.erase x, site (σ y)) * ∏ a ∈ F, G.edge a σ) := by
      simpa using G.weight_update hx σ (σ x)
    unfold g
    change _ = G.weight F (Function.update σ x (!(σ x))) *
      site (!(Function.update σ x (!(σ x)) x)) * f σ
    rw [Function.update_self, Bool.not_not, G.weight_update hx, hw]
    ring
  calc
    _ = (∑ σ, G.weight F σ * site (σ x) * f σ) + ∑ σ, g σ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold g
      have p : site (σ x) + site (!(σ x)) = 1 := by
        cases σ x
        · exact (add_comm _ _).trans site_sum
        · exact site_sum
      rw [← add_mul, ← mul_add, p, mul_one]
    _ = _ := by
      rw [h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change _ + G.weight F σ * site (!(σ x)) * f (Function.update σ x (!(σ x))) = _
      rw [Fintype.sum_bool]
      have hσ := Function.update_eq_self x σ
      cases h0 : σ x <;> rw [h0] at hσ <;> simp only [Bool.not_false,Bool.not_true,hσ] <;> ring

theorem resample₂ {F : Finset A} {x : V} (hx : G.free F x)
    (f : Spin V → Spin V → S) :
    (∑ σ, ∑ τ, G.weight F σ * G.weight F τ * f σ τ) =
      ∑ σ, ∑ τ, G.weight F σ * G.weight F τ *
        ∑ y, ∑ z, site y * site z * f (Function.update σ x y) (Function.update τ x z) := by
  calc
    _ = ∑ σ, G.weight F σ * (∑ τ, G.weight F τ *
          ∑ z, site z * f σ (Function.update τ x z)) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← G.resample hx (f σ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [G.resample hx (fun σ => ∑ τ, G.weight F τ *
        ∑ z, site z * f σ (Function.update τ x z))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      ring

def dropSite (x : V) (L : List V) : List V := L.filter (· != x)

omit [Fintype V] in
theorem marks_update (x : V) (L : List V) (σ τ : Spin V) (y z : Bool) :
    marks L (Function.update σ x y) (Function.update τ x z) =
      (dis y z)^L.count x * marks (dropSite x L) σ τ := by
  induction L with
  | nil => simp [dropSite]
  | cons a l ih =>
    rw [marks_cons,ih]
    by_cases h : a = x
    · subst a
      simp only [dropSite, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.count_cons_self, Function.update_self, pow_succ]
      ring
    · simp [dropSite,List.count_cons, h, Ne.symm h,Function.update_of_ne h]
      ring

private theorem signs (n : ℕ) : (-1 : S)^n = 1 ∨ (-1 : S)^n = -1 := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with p|p
    · right; rw [p,one_mul]
    left; rw [p,neg_mul_neg,one_mul]

theorem dis_avg (n : ℕ) (hn : 0 < n) :
    (∑ y, ∑ z, site y * site z * (dis y z)^n) = 0 ∨
    (∑ y, ∑ z, site y * site z * (dis y z)^n) = W * c (1/2) := by
  simp only [Fintype.sum_bool, dis, sign, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, zero_pow (Nat.ne_of_gt hn), one_pow, mul_zero, zero_add, add_zero, mul_one]
  rw [mul_comm (site false) (site true), site_mul]
  rcases signs n with h|h
  · right
    rw [h]
    have eq : c (1/4) + c (1/4) = c (1/2) := by rw [← map_add]; norm_num
    linear_combination W * eq
  · left; rw [h]; ring

/-- An isolated disagreement consumes at least one degree in w.
Odd multiplicity vanishes, and even multiplicity costs exactly w/2. -/
theorem remove_isolated {F : Finset A} {x : V} (hx : G.free F x) (L : List V)
    (hxL : x ∈ L) (v : V) :
    G.pair F L v = 0 ∨ G.pair F L v = W * c (1/2) * G.pair F (dropSite x L) v := by
  by_cases hv : v = x
  · subst v
    left
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
    by_cases he : σ x = τ x
    · rw [marks_consistent hxL σ τ he]; ring
    · rw [agr, if_neg he, mul_zero]
  let e := ∑ y, ∑ z, site y * site z * (dis y z)^L.count x
  have main : G.pair F L v = e * G.pair F (dropSite x L) v := by
    unfold pair
    simp_rw [mul_assoc (_ * _) (marks _ _ _)]
    rw [G.resample₂ hx (fun σ τ => marks L σ τ * agr (σ v) (τ v))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold e
    simp only [marks_update, Function.update_of_ne hv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rcases dis_avg _ (List.count_pos_iff.mpr hxL) with h|h
  · left; rw [main,show e = 0 from h,zero_mul]
  · right; rw [main,show e = W * c (1/2) from h]
end Data
end Ising
