import Mathlib.Data.Fintype.BigOperators
import ConvexLarge.Routing
import ConvexLarge.ReadTour
import ConvexGrowth.Frame

/-! The Euler tour reads a word with all letter frequencies equal.
Append one increasing copy of the alphabet. The extra endpoint test allows a
partial bin to be added at the top. -/
namespace ConvexLarge
open List LocalConvex

variable {V : Type} [DecidableEq V] {Q R : Queues V}
  {x z : V} {p : List V} {H X : V → ℕ} {k : ℕ}

theorem Run.extend (h : Run Q x p R z) (hl : Legal H X k Q)
    {t : List ℕ} (ht : Good k (X z::H z::t)) :
    Good k (X x :: p.map H ++ H z::t) := by
  induction h with
  | stop => exact ht
  | @step Q R x y z p u head hr ih =>
    have hh := hl x y (by simp [head])
    have hg := ih (hl.pop head) ht
    rw [hh.1] at hg
    have hp : (p.map H ++ H z::t).headD (H z)=H y := by
      have := hr.first
      cases p <;> simp_all only [map_cons,map_nil,cons_append,nil_append,headD_cons,headD_nil]
    rw [map_cons,cons_append]
    change Good k (X x::H x::(p.map H ++ H z::t))
    change Good k (H x::(p.map H ++ H z::t)) at hg
    cases he : p.map H ++ H z::t with
    | nil => simp at he
    | cons a r =>
      rw [he,headD_cons] at hp
      rw [he] at hg
      exact good_cons.mpr ⟨hp.symm ▸ hh.2,hg⟩

theorem count_image [Fintype V] (p : List V) (H : V → ℕ) (y : ℕ) :
    (p.map H).count y = ∑ v, if H v=y then p.count v else 0 := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have he (v : V) :
        (if H v=y then (x::p).count v else 0) =
        (if H v=y then p.count v else 0) + (if x=v then (if H x=y then 1 else 0) else 0) := by
      by_cases hh : x=v
      · subst v; by_cases h : H x=y <;> simp [h]
      rw [count_cons_of_ne hh,if_neg hh,Nat.add_zero]
    rw [map_cons,count_cons,ih]
    simp_rw [he]
    simp [Finset.sum_add_distrib]

structure Word (k L m : ℕ) (w : List ℕ) : Prop where
  starts : ∃ t, w=0::t
  good : Good k (0 :: w ++ [L])
  lt : ∀ x ∈ w, x<L
  count : ∀ x < L, w.count x=m

def times (D C : ℕ) := (2*D+1)*(C+2)+1

variable {K C L D : ℕ}

theorem tour_count {Q : Queues (Place L D)} {u : List (Place L D)} {x : Place L D}
    (ht : Tour Q x u) (hn : ∀ v, (Q v).length=C+2) {y : ℕ} (hy : y<L) :
    (u.map height ++ range L).count y = times D C := by
  rw [count_append,count_eq_one_of_mem nodup_range (mem_range.mpr hy),
    count_image,Fintype.sum_prod_type]
  simp_rw [ht.counts,hn]
  have he (i : Fin L) (j : Slot D) : height (i,j)=y ↔ i=⟨y,hy⟩ :=
    by change i.val = (⟨y,hy⟩ : Fin L).val ↔ _; exact Fin.ext_iff.symm
  simp_rw [he, Finset.sum_ite_irrel]
  simp [Slot,times]

theorem tour_word {Q : Queues (Place L D)} {u : List (Place L D)}
    {hL : 0 < L} (ht : Tour Q (root hL D) u)
    (hl : Legal height prior (K+1) Q) (hn : ∀ v, (Q v).length=C+2) :
    Word (K+1) L (times D C) (u.map height ++ range L) := by
  constructor
  · have hh := Run.first ht
    cases u with
    | nil =>
      obtain ⟨l,rfl⟩ : ∃ l, L=l+1 := ⟨L-1,by omega⟩
      simp [range_eq_range',range'_succ]
    | cons x u =>
      rw [headD_cons] at hh
      subst x
      exact ⟨_,rfl⟩
  · have hg : Good (K+1) (0::range (L+1)) := by
      obtain ⟨l,rfl⟩ : ∃ l, L=l+1 := ⟨L-1,by omega⟩
      rw [range_eq_range',range'_succ]
      apply good_cons.mpr
      exact ⟨by omega,ConvexGrowth.good_range (K+1) 0 (l+1+1)⟩
    rw [cons_append,append_assoc,← range_succ]
    have hr : ∃ t, range (L+1)=0::t := ⟨range' 1 L,by rw [range_eq_range',range'_succ]⟩
    obtain ⟨t,he⟩ := hr
    rw [he] at hg ⊢
    have hp : Good (K+1) (prior (root hL D)::height (root hL D)::t) := by
      rwa [root_prior,root_height]
    simpa only [root_height,root_prior] using Run.extend ht hl hp
  · intro y hy
    rcases mem_append.mp hy with ha|ha
    · obtain ⟨v,_,rfl⟩ := mem_map.mp ha
      exact v.1.isLt
    exact mem_range.mp ha
  exact fun _ hy => tour_count ht hn hy

end ConvexLarge
