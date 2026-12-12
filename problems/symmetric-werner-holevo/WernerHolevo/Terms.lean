import WernerHolevo.Expansion
import WernerHolevo.RawSystem

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Small

open Quad

variable {x : ℕ → ℝ} {a b : List Poly}

def read (x : ℕ → ℝ) (u : Atom) : ℂ := ⟨x u.re,x u.im⟩

def TrueAt (x : ℕ → ℝ) (L : List Poly) := ∀ p ∈ L, eval x p = 0

def Root (r : ℕ) (x : ℕ → ℝ) :=
  x 0 = 1 ∧ x 1 = 0 ∧ TrueAt x (equations r)

theorem root_of_solved {r : ℕ} (h : Solved r) : ∃ x, Root r x := by
  obtain ⟨x,hx,hx',hs⟩ := h
  refine ⟨x,hx,hx',?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact hs i

theorem append_true : TrueAt x (a++b) ↔ TrueAt x a ∧ TrueAt x b := by
  simp only [TrueAt,List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩,
    fun ⟨u,v⟩ p hp => hp.elim (u p) (v p)⟩

theorem seq_true {l} {f : ℕ → List Poly} (h : TrueAt x (seq l f)) (i) (hi : i < l) :
    TrueAt x (f i) := by
  intro p hp
  exact h p (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hp⟩)

theorem seq_eval (x : ℕ → ℝ) (l : ℕ) (f : ℕ → Poly) :
    eval x (seq l f) = ∑ i : Fin l, eval x (f i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => eval x (f j))]
  induction l with
  | zero => simp [seq,eval]
  | succ l ih =>
    rw [sum_range_succ,← ih,seq,List.range_succ,List.flatMap_append]
    simp [seq,eval_append]

theorem product_eq {u v w : Atom} (hx : x 0 = 1) (h : TrueAt x (productEq u v w)) :
    read x u * read x v = read x w := by
  have hr := h _ List.mem_cons_self
  have hi := h _ (List.mem_cons.mpr (Or.inr List.mem_cons_self))
  simp [productEq,rprod,iprod,eval,hx] at hr hi
  apply Complex.ext
  · simp [read,Complex.mul_re]
    linarith
  simp [read,Complex.mul_im]
  linarith

theorem eval_rdot (x : ℕ → ℝ) (u v : Atom) :
    eval x (rdot u v) = (read x u * conj (read x v)).re := by
  simp [read,rdot,eval]

theorem eval_idot (x : ℕ → ℝ) (u v : Atom) :
    eval x (idot u v) = (read x u * conj (read x v)).im := by
  simp [read,idot,eval]
  ring

theorem cross_eq {r d e : ℕ} (h : TrueAt x [cross r d e rdot,cross r d e idot]) :
    ∑ i : Fin (m r), read x (H r i d) * conj (read x (H r i e)) = 0 := by
  have hr := h _ List.mem_cons_self
  have hi := h _ (List.mem_cons.mpr (Or.inr List.mem_cons_self))
  simp only [cross,seq_eval,eval_rdot,eval_idot] at hr hi
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.zero_re] using hr
  simpa only [Complex.im_sum,Complex.zero_im] using hi

def weight (d : ℕ) : ℂ := if d=0 then 1 else 2

theorem diagonal_eq {r d : ℕ} (hx : x 0 = 1) (h : eval x (diag r d) = 0) :
    weight d * ∑ i : Fin (m r), read x (H r i d) * conj (read x (H r i d)) = 1 := by
  let s := ∑ i : Fin (m r), read x (H r i d) * conj (read x (H r i d))
  have hs : s.im = 0 := by simp [s,Complex.im_sum,mul_comm]
  have hr : eval x (seq (m r) fun i => rdot (H r i d) (H r i d)) = s.re := by
    simp [s,seq_eval,eval_rdot,Complex.re_sum]
  change weight d * s = _
  rw [diag,eval_append] at h
  by_cases h0 : d=0
  · simp only [h0,↓reduceIte] at hr h
    rw [hr] at h
    simp [eval,hx] at h
    simp [weight,h0]
    apply Complex.ext
    · simp
      linarith
    simp [hs]
  simp only [if_neg h0,eval_append,hr] at h
  simp [eval,hx] at h
  rw [weight,if_neg h0]
  apply Complex.ext
  · simp
    linarith
  simp [hs]

end Small

end WernerHolevo
