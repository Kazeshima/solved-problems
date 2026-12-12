import WernerHolevo.Gauge

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Five

abbrev X := Fin 5
abbrev Edge := {p : X × X // p.1 < p.2}

def color (a b : X) : ℕ :=
  if a = 0 ∨ b = 0 then 0
  else if a+b = 0 then 1
  else if (a.val+b.val)%2 = 0 then 2
  else 0

def pow (a : ℕ) := root 3 ^ a

theorem pow_unit (a : ℕ) : UnitPhase (pow a) := (unitRoot (by decide : 3 ≠ 0)).pow _

theorem pow_pair (a b : ℕ) : pow a * conj (pow b) = pow ((a+2*b)%3) := by
  have hb : conj (pow b) = pow (2*b) := by
    apply mul_left_cancel₀ (pow_unit b).ne
    rw [show pow b * conj (pow b) = 1 from pow_unit b]
    unfold pow
    rw [← pow_add, show b + 2*b = 3*b by omega, pow_mul,
      (primitive (by decide : 3 ≠ 0)).pow_eq_one, one_pow]
  rw [hb]
  unfold pow
  rw [← pow_add]
  conv => lhs; rw [← Nat.mod_add_div (a+2*b) 3]
  rw [pow_add, pow_mul, (primitive (by decide : 3 ≠ 0)).pow_eq_one, one_pow, mul_one]

def M : Mat X := fun a b => if a = b then 0 else pow (color a b) / 2

def diff (a c b : X) := (color a b + 2*color c b)%3

set_option synthInstance.maxSize 4096 in
theorem colors : ∀ a c : X, a ≠ c → ∃ p q r : X, ∀ b : X,
    (b=p ↔ (a ≠ b ∧ c ≠ b ∧ diff a c b = 0)) ∧
    (b=q ↔ (a ≠ b ∧ c ≠ b ∧ diff a c b = 1)) ∧
    (b=r ↔ (a ≠ b ∧ c ≠ b ∧ diff a c b = 2)) := by
  decide +kernel

theorem row_distinct (a c : X) (h : a ≠ c) :
    ∑ b, M a b * conj (M c b) = 0 := by
  obtain ⟨p,q,r,H⟩ := colors a c h
  have each (b : X) : M a b * conj (M c b) =
      (if b=p then pow 0/4 else 0) + (if b=q then pow 1/4 else 0) +
      (if b=r then pow 2/4 else 0) := by
    rcases H b with ⟨hp,hq,hr⟩
    simp only [hp,hq,hr]
    by_cases hab : a = b
    · simp [M,hab]
    by_cases hcb : c = b
    · simp [M,hcb]
    rw [M, M, if_neg hab, if_neg hcb, map_div₀, map_ofNat, div_mul_div_comm, pow_pair]
    change pow (diff a c b) / _ = _
    simp only [hab,hcb,ne_eq,not_false_eq_true,true_and]
    have hb : diff a c b < 3 := Nat.mod_lt _ (by decide)
    interval_cases he : diff a c b <;> norm_num
  have hz := (primitive (by decide : 3 ≠ 0)).geom_sum_eq_zero (by decide)
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_three] at hz
  simp_rw [each]
  simp [sum_add_distrib, pow]
  norm_num at hz
  linear_combination hz / 4

theorem row_same (a : X) : ∑ b, M a b * conj (M a b) = 1 := by
  have each (b : X) : M a b * conj (M a b) = 1/4 - (if a=b then 1/4 else 0) := by
    by_cases h : a = b
    · simp [M,h]
    have h' := pow_unit (color a b)
    unfold UnitPhase at h'
    rw [M, if_neg h, if_neg h, map_div₀, map_ofNat, div_mul_div_comm, h']
    norm_num
  simp_rw [each]
  norm_num [sum_sub_distrib,X]

theorem good : Good M := by
  constructor
  · intro a b
    have hc : color a b = color b a := by
      unfold color
      simp only [or_comm, add_comm]
    simp only [M,hc, eq_comm]
  intro a c
  by_cases h : a = c
  · subst c
    rw [row_same, pick_yes rfl]
  rw [row_distinct a c h,pick_no h]

theorem active (a b : X) : M a b ≠ 0 ↔ a ≠ b := by
  by_cases h : a = b
  · simp [M,h]
  rw [M, if_neg h]
  exact iff_of_true (div_ne_zero (pow_unit _).ne (by norm_num)) h

theorem size (a b : X) (h : M a b ≠ 0) :
    4 * (M a b * conj (M a b)) = 1 + pick (a = b) := by
  have hn := (active a b).mp h
  have e := pow_unit (color a b)
  unfold UnitPhase at e
  rw [M, if_neg hn, map_div₀, map_ofNat, div_mul_div_comm, e, pick_no hn]
  norm_num

theorem gauge (m : X → Mark) (k : ℕ)
    (h : ∀ a b, a ≠ b → k ≤ (m a).freq + (m b).freq) :
    Gauge m k M (Subtype.val : Edge → X × X) where
  good := good
  enough a b hab := h a b ((active _ _).mp hab)
  size := size
  hits a b hab := by
    rcases lt_or_gt_of_ne ((active _ _).mp hab) with h'|h'
    · exact ⟨⟨(a,b),h'⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨⟨(b,a),h'⟩,Or.inr ⟨rfl,rfl⟩⟩

end Five

end WernerHolevo
