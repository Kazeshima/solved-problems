import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
Finite conditional sampling. Every outcome has equal weight. On
every event determined by the first t draws, a particular next
receiver has conditional probability at most 1/D. Nonnegative
time-t observables can be charged against D times the number of
actual samples. The two-draw estimate needs no independence.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation
variable {α β : Type} (Ω : Finset β) (J : β → ℕ → α)

def Seen (t : ℕ) (u v : β) := ∀ s < t, J u s = J v s

def Known (t : ℕ) (S : Finset β) : Prop :=
  ∀ u ∈ S, ∀ v ∈ Ω, Seen J t u v → v ∈ S

def Upper (D t : ℕ) : Prop :=
  ∀ S ⊆ Ω, Known Ω J t S → ∀ r,
    D * (S.filter (fun u => J u t = r)).card ≤ S.card

def Adapted {γ : Type} (t : ℕ) (f : β → γ) := ∀ u v, Seen J t u v → f u = f v

variable {Ω J} {D t : ℕ}

theorem Upper.weight (hs : Upper Ω J D t) (r : α)
    (f : β → ℝ) (hp : ∀ u, 0 ≤ f u) (hf : Adapted J t f) :
    D * (∑ u ∈ Ω, if J u t = r then f u else 0) ≤ ∑ u ∈ Ω, f u := by
  have hm : ∀ u ∈ Ω, f u ∈ Ω.image f := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm f,mul_sum]
  apply sum_le_sum
  intro w hw
  obtain ⟨a,_,rfl⟩ := mem_image.mp hw
  let S := Ω.filter (fun u => f u = f a)
  have hk : Known Ω J t S := by
    intro u hu v hv he
    exact mem_filter.mpr ⟨hv,(hf u v he).symm.trans (mem_filter.mp hu).2⟩
  have hu := hs S (filter_subset _ _) hk r
  let T := S.filter (fun u => J u t = r)
  have hc : (D : ℝ) * T.card ≤ S.card := by exact_mod_cast hu
  rw [← sum_filter]
  have h1 : (∑ u ∈ T, f u) = T.card * f a := by
    refine (sum_congr rfl (g := fun _ => f a) ?_).trans (by simp)
    exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  have h2 : (∑ u ∈ S, f u) = S.card * f a := by
    refine (sum_congr rfl (g := fun _ => f a) ?_).trans (by simp)
    exact fun _ h => (mem_filter.mp h).2
  rw [h1,h2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (hp _)

variable [Fintype α]

theorem Upper.draw (hs : Upper Ω J D t) (f : β → α → ℝ)
    (hp : ∀ u r, 0 ≤ f u r) (hf : Adapted J t f) :
    D * (∑ u ∈ Ω, f u (J u t)) ≤ ∑ u ∈ Ω, ∑ r, f u r := by
  have he : (∑ u ∈ Ω, f u (J u t)) =
      ∑ r, ∑ u ∈ Ω, if J u t = r then f u r else 0 := by
    rw [sum_comm (s := univ)]
    simp
  rw [he,mul_sum,sum_comm (s := Ω)]
  apply sum_le_sum
  intro r _
  exact hs.weight r (fun u => f u r) (fun u => hp u r)
    (fun u v h => congrFun (hf u v h) r)

theorem Upper.pair (hs : Upper Ω J D t) (ht : Upper Ω J D (t+1))
    (f : β → α → α → ℝ)
    (hp : ∀ u r s, 0 ≤ f u r s) (hf : Adapted J t f) :
    (D : ℝ)^2 * (∑ u ∈ Ω, f u (J u t) (J u (t+1))) ≤
      ∑ u ∈ Ω, ∑ r, ∑ s, f u r s := by
  have hu := ht.draw (fun u => f u (J u t)) (fun u s => hp _ _ _) (by
    intro u v h
    dsimp only
    rw [hf u v (fun k hk => h k (by omega)),h t (by omega)])
  have hv := hs.draw (fun u r => ∑ s, f u r s)
    (fun u r => sum_nonneg (fun s _ => hp _ _ _)) (by
      intro u v h
      dsimp only
      rw [hf u v h])
  rw [pow_two,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans hv


theorem Upper.draw_nat (hs : Upper Ω J D t) (f : β → α → ℕ)
    (hf : Adapted J t f) :
    D * (∑ u ∈ Ω, f u (J u t)) ≤ ∑ u ∈ Ω, ∑ r, f u r := by
  have h := hs.draw (fun u r => (f u r : ℝ)) (fun _ _ => Nat.cast_nonneg _) (by
    intro u v h
    dsimp only
    rw [hf u v h])
  dsimp only at h
  exact_mod_cast h

end StateMaximum.Allocation
