import ConvexLarge.Words
import ConvexLarge.FlatRoute

/-! A choice of one independent table per interior height gives
an injective family of balanced words. -/
namespace ConvexLarge.Flat
open List
open scoped Classical

variable {K C D L : ℕ}

def margin (D : ℕ) := D*D+D

theorem layer_pos (hC : 0 < C) (hS : K ≤ 2*D+1) : 0 < Fintype.card (Layer K C D) := by
  have hh := tables_count hC hS
  have ht := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos (K*C)) (n:=(2*D+1-K)*C))
    (Nat.factorial_pos (K*C))
  exact Nat.pos_of_mul_pos_right (ht.trans_le hh)

theorem word_family (hL : 0 < L) (hD : 0 < D) (hK : 0 < K) (hC : 0 < C)
    (hS : K ≤ 2*D+1) :
    ∃ out : Assignment L D K C → List ℕ, Function.Injective out ∧
      ∀ f, Word (K+1) L (times D C) (out f) := by
  obtain ⟨A⟩ := Fintype.card_pos_iff.mp (layer_pos hC hS)
  obtain ⟨R,run,hp,ht,hi⟩ := schedule_tours hL hD hK hC A
  refine ⟨fun f => (run f).map height ++ range L,
    fun _ _ he => hi (append_cancel_right he),?_⟩
  intro f
  apply tour_word (ht f) (schedule_legal hp hK hC A f)
  intro v
  rw [concatQ,length_append,network_length,hp.two]

theorem inside_count (L D : ℕ) :
    L-margin D ≤ Fintype.card {y : Fin L // Interior D y} := by
  let f : Fin (L-margin D) → {y : Fin L // Interior D y} := fun a =>
    ⟨⟨D*D + a.val, by have := a.isLt; unfold margin at this; omega⟩, by
      have hh := a.isLt
      unfold margin at hh
      simp only [Interior]
      omega⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Fin.ext (Nat.add_left_cancel (Fin.mk.inj (congrArg Subtype.val he)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem many_assignments (hC : 0 < C) (hS : K ≤ 2*D+1) (L : ℕ) :
    Fintype.card (Layer K C D) ^ (L-margin D) ≤ Fintype.card (Assignment L D K C) := by
  unfold Assignment
  rw [Fintype.card_fun]
  exact Nat.pow_le_pow_right (layer_pos hC hS) (inside_count L D)

end ConvexLarge.Flat
