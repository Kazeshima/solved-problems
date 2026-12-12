import Rhombus.PatchBurnside
import Rhombus.Complement

/-!
# The four extra symmetries of a square

A quarter turn leaves one freely chosen list. An edge-axis reflection leaves
two freely chosen lists of positive complementary weights.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

private theorem quarter_fiber (k a : ℕ) :
    (fiber (2*k) k (shift 1) ((a,a),(a,a))).card = (words (2*k) k).card := by
  refine card_bij' (fun w _ => w.1.1) (fun l _ => ((l,l),(l,l))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x,y⟩,z,w⟩ h
    simp [fiber,fills,shift,show 2*k-k=k by omega] at h
    exact h.1.1.1
  · intro l h
    simp [fiber,fills,shift,show 2*k-k=k by omega,h]
  · rintro ⟨⟨x,y⟩,z,w⟩ h
    simp only [fiber,shift,mem_filter,Prod.mk.injEq] at h ⊢
    obtain ⟨_,⟨rfl,rfl⟩,rfl,_⟩ := h
    simp
  · intros; rfl

theorem quarter_count (k : ℕ) (hk : 1 ≤ k) :
    (rotations (2*k) k 1 : ℚ) = (2*(k : ℚ)-1) * ((2:ℚ)^k / 2) := by
  unfold rotations fixedPatches
  have he : ∀ p ∈ fixed (2*k) k (spin 1),
      (fiber (2*k) k (shift 1) p).card = (words (2*k) k).card := by
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [fixed,mem_filter,spin,Prod.mk.injEq] at h
    obtain ⟨_,⟨rfl,rfl⟩,rfl,_⟩ := h
    exact quarter_fiber k _
  rw [sum_congr rfl he, sum_const, quarter_turn, smul_eq_mul, Nat.cast_mul,
      card_words _ _ (by omega), Nat.cast_sub (by omega : 1 ≤ 2*k)]
  push_cast
  have h := ways_positive (2*k) k (by omega) hk (by omega)
  rw [show ways (2*k) k = (2:ℚ)^k / 2 by linarith]

theorem inverse_count (k : ℕ) :
    rotations (2*k) k 3 = rotations (2*k) k 1 := by
  have he : fixed (2*k) k (spin 3) = fixed (2*k) k (spin 1) := by
    ext ⟨⟨a,b⟩,c,d⟩
    simp [fixed,spin]
    omega
  unfold rotations fixedPatches
  rw [he]
  refine sum_congr rfl ?_
  intro p _
  congr 1
  ext w
  simp only [fiber,mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun h => (congrArg (shift 1) h).symm,fun h => (congrArg (shift 3) h).symm⟩

private theorem edge_one_fiber (k b : ℕ) (hb : b < 2*k) :
    (fiber (2*k) k (fun w => mirror (shift 1 w)) ((k,b),(k,2*k-b))).card =
      (words (2*k) (2*k-b) ×ˢ words (2*k) b).card := by
  have he : fills (2*k) k ((k,b),(k,2*k-b)) =
      (words (2*k) (2*k-b) ×ˢ words (2*k) (2*k-b)) ×ˢ
      (words (2*k) b ×ˢ words (2*k) b) := by
    simp [fills,show 2*k-k = k by omega, show k+k = 2*k by omega,
      show 2*k-(2*k-b) = b by omega]
  unfold fiber
  rw [he]
  refine card_bij' (fun w _ => (w.1.1,w.2.1))
    (fun p _ => ((p.1,p.1.reverse),(p.2,p.2.reverse))) ?_ ?_ ?_ ?_
  · intro w h
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_product.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1⟩
  · rintro ⟨x,z⟩ h
    simp [mirror,shift] at h ⊢
    exact h
  · rintro ⟨⟨x,y⟩,z,w⟩ h
    simp only [mem_filter,mirror,shift,Prod.mk.injEq] at h ⊢
    exact ⟨⟨trivial,h.2.1.2⟩,trivial,h.2.2.2⟩
  · intros; rfl

private theorem edge_three_fiber (k a : ℕ) (ha : a < 2*k) :
    (fiber (2*k) k (fun w => mirror (shift 3 w)) ((a,k),(2*k-a,k))).card =
      (words (2*k) (2*k-a) ×ˢ words (2*k) a).card := by
  have he : fills (2*k) k ((a,k),(2*k-a,k)) =
      (words (2*k) (2*k-a) ×ˢ words (2*k) a) ×ˢ
      (words (2*k) a ×ˢ words (2*k) (2*k-a)) := by
    simp [fills,show 2*k-k = k by omega, show k+k = 2*k by omega,
      show 2*k-(2*k-a) = a by omega]
  unfold fiber
  rw [he]
  refine card_bij' (fun w _ => w.1) (fun p _ => (p,(p.2.reverse,p.1.reverse))) ?_ ?_ ?_ ?_
  · intro w h
    exact (mem_product.mp (mem_filter.mp h).1).1
  · rintro ⟨x,y⟩ h
    simp [mirror,shift] at h ⊢
    exact ⟨h,h.2,h.1⟩
  · rintro ⟨⟨x,y⟩,z,w⟩ h
    simp only [mem_filter,mirror,shift,Prod.mk.injEq] at h ⊢
    exact ⟨trivial,h.2.2.1,h.2.2.2⟩
  · intros; rfl

private theorem edge_weight (k b : ℕ) (hb : 1 ≤ b ∧ b < 2*k) :
    ((words (2*k) (2*k-b) ×ˢ words (2*k) b).card : ℚ) = halfUnit (2*k) := by
  rw [card_product,Nat.cast_mul,card_words _ _ (by omega),card_words _ _ (by omega),
    ways_complement (2*k) _ _ (by omega) (by omega),if_neg (by omega),if_neg (by omega)]
  ring

theorem edge_one_count (k : ℕ) :
    (reflections (2*k) k 1 : ℚ) = ((2*k-1 : ℕ) : ℚ) * halfUnit (2*k) := by
  unfold reflections fixedPatches
  rw [Nat.cast_sum, ← first_edge_axis k, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  rintro ⟨⟨a,b⟩,c,d⟩ h
  simp [fixed,spin,rev] at h
  rw [show a=k by omega,show c=k by omega,show d=2*k-b by omega,
    edge_one_fiber k b (by omega)]
  exact edge_weight k b (by omega)

theorem edge_three_count (k : ℕ) :
    (reflections (2*k) k 3 : ℚ) = ((2*k-1 : ℕ) : ℚ) * halfUnit (2*k) := by
  unfold reflections fixedPatches
  rw [Nat.cast_sum, ← second_edge_axis k, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  rintro ⟨⟨a,b⟩,c,d⟩ h
  simp [fixed,spin,rev] at h
  rw [show b=k by omega,show d=k by omega,show c=2*k-a by omega,
    edge_three_fiber k a (by omega)]
  exact edge_weight k a (by omega)

end
end Rhombus.Corona
