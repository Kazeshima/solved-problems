import Fracton.Grid
import Fracton.Strip
import Fracton.Bounds

/-! Upper bound by setting selected vertex generators to zero one at a time. -/

noncomputable section
namespace Fracton
open Module

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] {n : ℕ}

theorem row_anti {c d : Fin (n+1) → Op V} {q : Op V}
    (hc : ∀ i, Anti (c i) q) (hd : ∀ i, Anti (d i) q) : Anti (row c d) q :=
  Anti.add (Anti.sum _ _ (fun i _ =>
    (hd i.castSucc).triple (hc i.succ) (hc i.castSucc))) ((hd _).triple (hc _) (hc _))

theorem strip_row {c d : Fin (n+1) → Op V} (m : Mode V)
    (hc : ∀ i, Anti (c i) m.c) (hd : ∀ i, Anti (d i) m.c) :
    m.strip (row c d) = row (fun i => m.strip (c i)) (fun i => m.strip (d i)) := by
  unfold row openSum
  rw [map_add,map_sum,m.strip_triple (hd _) (hc _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact m.strip_triple (hd _) (hc _)

namespace Frame
variable (F : Frame V I n) (M : Matrix I I ℂ)

theorem charge_nil (x : V) : F.charge M (F.charge M x) = 0 := by
  apply Anti.nil
  apply Anti.sum
  intro u _
  apply row_anti
  · intro i
    apply Anti.symm
    apply Anti.sum
    intro v _
    exact row_anti (fun j => F.vertex_anti j i v u) (fun j => (F.edge_avoids M i j u v).c)
  · intro i
    apply Anti.symm
    apply Anti.sum
    intro v _
    exact row_anti (fun j => (F.edge_avoids M j i v u).c.symm) (fun j => F.edge_anti M j i v u)

private def masked (u : I) (t : Finset (Fin (n+1))) (j : Fin (n+1)) : Op V :=
  if j ∈ t then F.vertex j u else 0

omit [Fintype I] in
private theorem masked_anti (u : I) (t : Finset (Fin (n+1))) (i j : Fin (n+1)) :
    Anti (F.masked u t j) (F.C i u).c := by
  unfold masked
  split
  · exact F.vertex_anti j i u u
  · exact Anti.zero _

omit [Fintype I] in
private theorem strip_masked (u : I) (t : Finset (Fin (n+1))) (i : Fin (n+1)) (hi : i ∉ t) :
    (fun j => (F.C i u).strip (F.masked u (insert i t) j)) = F.masked u t := by
  funext j
  by_cases e : j = i
  · subst j
    simp [masked,vertex,hi]
  · have h : (F.C i u).strip (F.vertex j u) = F.vertex j u :=
      (F.C i u).strip_fix (F.cc (Or.inl (Ne.symm e))).c.d
    by_cases hj : j ∈ t <;> simp [masked,e,hj,h]

variable [FiniteDimensional ℂ V]

private theorem remove_one [DecidableEq I] {s : Finset I} {u : I} (hu : u ∉ s) :
    count (F.grid M (insert u s)) ≤ count (F.grid M s) := by
  have ha (i : Fin (n+1)) : (F.C i u).Avoids (F.grid M s) := by
    apply Mode.Avoids.sum
    intro v hv
    have e : u ≠ v := fun eq => hu (eq.symm ▸ hv)
    exact row_avoids (fun j => (F.cc (i := i) (j := j) (Or.inr e)).c)
      (fun j => F.edge_avoids M i j u v)
  have he (t : Finset (Fin (n+1))) :
      count (F.grid M s + row (F.masked u t) (fun j => F.edge M j u)) ≤
      count (F.grid M s) := by
    induction t using Finset.induction_on with
    | empty => simp [masked,row,openSum]
    | @insert i t hi ih =>
      have hd (j) := (F.edge_avoids M i j u u).c
      have hf := F.masked_anti u (insert i t) i
      have h := (F.C i u).strip_count ((ha i).c.add (row_anti hf hd))
      have ed : (fun j => (F.C i u).strip (F.edge M j u)) = fun j => F.edge M j u :=
        funext (fun j => (F.C i u).strip_fix (F.edge_avoids M i j u u).d)
      rw [map_add,(F.C i u).strip_fix (ha i).d,strip_row _ hf hd,
        F.strip_masked u t i hi,ed] at h
      exact h.trans ih
  have e : F.grid M (insert u s) = F.grid M s + F.along M u := by
    unfold grid
    rw [Finset.sum_insert hu,add_comm]
  rw [e]
  have h : F.masked u Finset.univ = fun j => F.vertex j u := by
    funext j
    simp [masked]
  simpa only [h,along] using he Finset.univ

theorem upper (s : Finset I) : count (F.charge M) ≤ count (F.grid M s) := by
  classical
  have he (t : Finset I) : count (F.grid M (t ∪ s)) ≤ count (F.grid M s) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert u t _ ih =>
      rw [Finset.insert_union]
      by_cases h : u ∈ t ∪ s
      · rwa [Finset.insert_eq_of_mem h]
      · exact (F.remove_one M h).trans ih
  have h : Finset.univ ∪ s = Finset.univ := Finset.union_eq_left.mpr (Finset.subset_univ _)
  simpa only [charge,h] using he Finset.univ

theorem comparison [DecidableEq I] {N : Matrix I I ℂ} {s : Finset I}
    (hF : F.Full) (h : DualOn M N s) :
    Comparison (count (F.charge M)) (n+1) (Fintype.card I) s.card := by
  refine ⟨F.lower hF M,?_⟩
  rw [← F.calibrated hF h]
  exact_mod_cast F.upper M s

end Frame
end Fracton
