import ConvexLarge.Routing
import ConvexLarge.Rows
import Mathlib.Data.Fintype.BigOperators

/-! Each interior height selects a complete table independently.
At other heights use one fixed table. All these choices leave the
in-degree of every state unchanged. -/
namespace ConvexLarge.Flat
open List
open scoped Classical

local instance (L D : ℕ) : BEq (Place L D) := instBEqOfDecidableEq

variable {K C L D : ℕ}

def Interior (D : ℕ) (y : Fin L) := D*D ≤ y.val ∧ y.val+D < L
abbrev Assignment (L D K C : ℕ) := {y : Fin L // Interior D y} → Layer K C D

noncomputable def order (a : Layer K C D) (f : Assignment L D K C) (y : Fin L) :=
  if h : Interior D y then f ⟨y,h⟩ else a

noncomputable def network (a : Layer K C D) (f : Assignment L D K C) (hD : 0 < D) :
    Queues (Place L D) :=
  fun v => (row (order a f v.1) v.2).map (fun i => send L hD (v.1,i))

variable {a : Layer K C D} {f g : Assignment L D K C} {v u : Place L D} {hD : 0 < D}

theorem network_length (a : Layer K C D) (f : Assignment L D K C)
    (hD : 0 < D) (v : Place L D) : (network a f hD v).length=C := by
  rw [network,length_map,row_length]

theorem network_moves (hC : 0 < C) (he : u ∈ network a f hD v) : Moves hD K v u := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp he
  exact ⟨j,row_legal hC hj,rfl⟩

theorem sent_count (j : Slot D) (y z : Fin L) (p : List (Slot D)) (hD : 0 < D) :
    (p.map (fun i => send L hD (y,i))).count (send L hD (z,j)) =
      if y=z then p.count j else 0 := by
  by_cases hh : y=z
  · subst z
    rw [if_pos rfl]
    exact count_map_of_injective p (fun i => send L hD (y,i))
      (fun _ _ h => (Prod.mk.inj ((send L hD).injective h)).2) j
  rw [if_neg hh,count_eq_zero]
  intro h
  obtain ⟨i,_,he⟩ := mem_map.mp h
  exact hh (Prod.mk.inj ((send L hD).injective he)).1

theorem network_balanced (a : Layer K C D) (f : Assignment L D K C)
    (hD : 0 < D) (hC : 0 < C) : Balanced (network a f hD) := by
  intro u
  obtain ⟨⟨z,j⟩,rfl⟩ := (send L hD).surjective u
  rw [network_length,incoming,Fintype.sum_prod_type]
  have hh (y : Fin L) (i : Slot D) :
      (network a f hD (y,i)).count (send L hD (z,j)) =
      (if y=z then (row (order a f y) i).count j else 0) := by
    rw [network,sent_count j y z _ hD]
  simp_rw [hh,Finset.sum_ite_irrel,row_balance hC]
  simp

theorem network_inj (hC : 0 < C) (h : network a f hD = network a g hD) : f=g := by
  funext t
  rcases t with ⟨y,hy⟩
  apply row_restore hC
  intro i
  have he := congrFun h (y,i)
  have hi : Function.Injective (fun i => send L hD (y,i)) :=
    fun _ _ h => (Prod.mk.inj ((send L hD).injective h)).2
  have hh := map_injective_iff.mpr hi he
  simpa [order,hy] using hh

end ConvexLarge.Flat
