import LastEntry.Convolution
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi

/-! Prepending a low label acts as a derivation. Appending a new highest
label can be passed through a convolution if the second function vanishes
without high labels. -/

namespace LastEntry
open PoweredCatalan Finset

def unitS : Series := fun _ a => if a = [] then 1 else 0
def above (t : ℕ) (a : Word) : Prop := ∀ i ∈ a, t < i
def ceiling (t : ℕ) (a : Word) : ℕ := max t (high a) + 1
def up (f : Series) : Series := fun t a => f t (a ++ [ceiling t a])
def put (x : ℕ) (f : Series) : Series := fun t a => f t (x::a)

variable {a p r : Word} {x t M : ℕ} {f g h k : Series}

theorem fresh (t : ℕ) (a : Word) (x : ℕ) (hx : x ∈ a) :
    x < ceiling t a := Nat.lt_succ_of_le (le_max_of_le_right (le_high hx))

theorem below (t : ℕ) (a : Word) : t < ceiling t a :=
  Nat.lt_succ_of_le (le_max_left _ _)

theorem expand (ha : Alphabet M a) (t : ℕ) :
    Alphabet (ceiling t a + 1) (a ++ [ceiling t a]) := by
  refine ⟨List.pairwise_append.mpr ⟨ha.1,by simp,?_⟩,?_⟩
  · intro j hj i hi
    rw [List.mem_singleton] at hi
    exact hi.symm ▸ fresh t a _ hj
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact ⟨(ha.2 _ h).1, Nat.lt_succ_of_lt (fresh t a _ h)⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩

theorem extreme (h : x ≤ t) (a : Word) :
    max t (high (x::a)) = max t (high a) := by
  rw [high,← max_assoc,max_eq_left h]

theorem up_cons (h : x ≤ t) (f : Series) (a : Word) :
    up f t (x::a) = up (put x f) t a := by
  simp only [up,put,List.cons_append,ceiling,extreme h]

theorem dist_zero (a : Word) : distribute a (fun _ _ => 0) = 0 := by
  induction a <;> simp_all [distribute]

theorem unit_conv (f : Series) : unitS ⋄ f = f := by
  funext t a
  unfold conv
  suffices hh : ∀ a : Word, ∀ g : Word → ℤ,
      distribute a (fun p r => if r = [] then g p else 0) = g a by
    simp only [unitS,ite_mul,one_mul,zero_mul]
    conv_lhs =>
      arg 2; ext p r
      rw [show (if r = [] then f (max t (high r)) p else 0) =
        if r = [] then f t p else 0 by by_cases hr : r = [] <;> simp [hr,high]]
    exact hh a (f t)
  intro w
  induction w with
  | nil => simp [distribute]
  | cons y w ih =>
    intro g
    simp only [distribute,List.cons_ne_nil,if_false,dist_zero,add_zero]
    exact ih (fun p => g (y::p))

theorem conv_add (f g h : Series) : f ⋄ (g+h) = f ⋄ g + f ⋄ h := by
  funext t a; simp only [conv,Pi.add_apply,mul_add,dist_add]

theorem add_conv (f g h : Series) : (f+g) ⋄ h = f ⋄ h + g ⋄ h := by
  funext t a; simp only [conv,Pi.add_apply,add_mul,dist_add]

theorem conv_scale (f g : Series) (c : ℤ) : f ⋄ (c • g) = c • (f ⋄ g) := by
  funext t a
  simp only [conv,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,dist_mul]

theorem scale_conv (f g : Series) (c : ℤ) : (c • f) ⋄ g = c • (f ⋄ g) := by
  funext t a
  simp only [conv,Pi.smul_apply,smul_eq_mul,mul_assoc,dist_mul]

theorem conv_left (ha : a.Nodup)
    (hg : ∀ r : Word, r.Sublist a → f t r = g t r) (k : Series) :
    (f ⋄ k) t a = (g ⋄ k) t a := by
  rw [conv_sum ha,conv_sum ha]
  apply sum_congr rfl
  rintro ⟨p,r⟩ hi
  rw [hg _ (mem_splits.mp hi).subRight]

theorem conv_right (ha : a.Nodup)
    (hg : ∀ u : ℕ, t ≤ u → ∀ p : Word, p.Sublist a → f u p = g u p) (k : Series) :
    (k ⋄ f) t a = (k ⋄ g) t a := by
  rw [conv_sum ha,conv_sum ha]
  apply sum_congr rfl
  rintro ⟨p,r⟩ hi
  rw [hg _ (le_max_left _ _) _ (mem_splits.mp hi).subLeft]

theorem leibniz (hx : x ≤ t) (f g : Series) (a : Word) :
    (f ⋄ g) t (x::a) = (put x f ⋄ g) t a + (f ⋄ put x g) t a := by
  simp only [conv,distribute,extreme hx,put]
  exact add_comm _ _

theorem conv_up (ha : a.Nodup) (t : ℕ) (f g : Series)
    (hg : ∀ u p, high p ≤ u → g u p = 0) :
    (f ⋄ up g) t a = up (f ⋄ g) t a := by
  rw [conv_sum ha,up,conv,dist_snoc,dist_sum ha,dist_sum ha]
  have hc : ∀ p r, Shard p r a →
      ceiling (max t (high r)) p = ceiling t a := by
    intro p r h
    rw [ceiling,ceiling,high_split h,max_assoc,max_comm (high r)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨p,r⟩ hi
  have hm := high_split (mem_splits.mp hi)
  have hl : ceiling t a ≤ high (r ++ [ceiling t a]) :=
    le_high (List.mem_append_right _ (.head _))
  have hu : high p ≤ max t (high (r ++ [ceiling t a])) := by
    unfold ceiling at *
    omega
  rw [hg _ _ hu,mul_zero,add_zero]
  rw [up,hc _ _ (mem_splits.mp hi)]

end LastEntry
