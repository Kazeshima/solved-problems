import Rhombus.PatchBurnside
import Rhombus.Palindromes

/-!
# Reflection fibers

The two fixed vertices require palindrome fillings. The other two vertices
are exchanged, so one arbitrary list determines both fillings.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def axisTerm (n j : ℕ) (p : Pair) : ℚ :=
  ((pals n (n+j-2*p.1)).card : ℚ) * (pals n (n+j-2*p.2)).card * ways n (p.1+p.2-j)

def axisSum (n j : ℕ) : ℚ := ∑ p ∈ cut ((n+j)/2) j, axisTerm n j p

private theorem axis_h_fiber (n k a c : ℕ) (hn : 2 ≤ n) (hk : k ≤ n)
    (ha : a ≤ n) (hc : c ≤ n) :
    ((fiber n k (fun w => mirror (shift 0 w)) ((a,n-c),(c,n-a))).card : ℚ) =
      axisTerm n k (a,c) := by
  let A := n+k-2*a
  let B := a+c-k
  let C := n+k-2*c
  have he : fills n k ((a,n-c),(c,n-a)) =
      (words n A ×ˢ words n B) ×ˢ (words n C ×ˢ words n B) := by
    unfold fills
    dsimp only
    rw [show n-a+k-a = A by unfold A; omega,
        show a+(n-k)-(n-c) = B by unfold B; omega,
        show n-c+k-c = C by unfold C; omega,
        show c+(n-k)-(n-a) = B by unfold B; omega]
  have hf : (fiber n k (fun w => mirror (shift 0 w)) ((a,n-c),(c,n-a))).card =
      ((pals n A ×ˢ pals n C) ×ˢ words n B).card := by
    unfold fiber
    rw [he]
    refine card_bij' (fun w _ => ((w.1.1,w.2.1),w.1.2))
      (fun p _ => ((p.1.1,p.2),(p.1.2,p.2.reverse))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x,y⟩,z,w⟩ h
      simp only [mem_filter,mem_product,mirror,shift,Prod.mk.injEq,mem_pals] at h ⊢
      exact ⟨⟨⟨h.1.1.1,h.2.1.1⟩,h.1.2.1,h.2.2.1⟩,h.1.1.2⟩
    · rintro ⟨⟨x,z⟩,y⟩ h
      simp only [mem_product,mem_pals] at h
      simp only [mem_filter,mem_product,reverse_words,mirror,shift,Prod.mk.injEq,
        List.reverse_reverse]
      exact ⟨⟨⟨h.1.1.1,h.2⟩,h.1.2.1,h.2⟩,⟨h.1.1.2,trivial⟩,h.1.2.2,trivial⟩
    · rintro ⟨⟨x,y⟩,z,w⟩ h
      simp only [mem_filter,mirror,shift,Prod.mk.injEq] at h
      exact Prod.ext rfl (Prod.ext rfl h.2.2.2)
    · intros; rfl
  rw [hf,card_product,card_product,Nat.cast_mul,Nat.cast_mul,card_words _ _ hn]
  rfl

private theorem axis_v_fiber (n k b d : ℕ) (hn : 2 ≤ n) (hk : k ≤ n)
    (hb : b ≤ n) (hd : d ≤ n) :
    ((fiber n k (fun w => mirror (shift 2 w)) ((n-b,b),(n-d,d))).card : ℚ) =
      axisTerm n (n-k) (b,d) := by
  let A := n+(n-k)-2*b
  let B := b+d-(n-k)
  let C := n+(n-k)-2*d
  have he : fills n k ((n-b,b),(n-d,d)) =
      (words n B ×ˢ words n A) ×ˢ (words n B ×ˢ words n C) := by
    unfold fills
    dsimp only
    rw [show d+k-(n-b) = B by unfold B; omega,
        show n-b+(n-k)-b = A by unfold A; omega,
        show b+k-(n-d) = B by unfold B; omega,
        show n-d+(n-k)-d = C by unfold C; omega]
  have hf : (fiber n k (fun w => mirror (shift 2 w)) ((n-b,b),(n-d,d))).card =
      ((pals n A ×ˢ pals n C) ×ˢ words n B).card := by
    unfold fiber
    rw [he]
    refine card_bij' (fun w _ => ((w.1.2,w.2.2),w.1.1))
      (fun p _ => ((p.2,p.1.1),(p.2.reverse,p.1.2))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x,y⟩,z,w⟩ h
      simp only [mem_filter,mem_product,mirror,shift,Prod.mk.injEq,mem_pals] at h ⊢
      exact ⟨⟨⟨h.1.1.2,h.2.1.2⟩,h.1.2.2,h.2.2.2⟩,h.1.1.1⟩
    · rintro ⟨⟨y,w⟩,x⟩ h
      simp only [mem_product,mem_pals] at h
      simp only [mem_filter,mem_product,reverse_words,mirror,shift,Prod.mk.injEq,
        List.reverse_reverse]
      exact ⟨⟨⟨h.2,h.1.1.1⟩,h.2,h.1.2.1⟩,⟨trivial,h.1.1.2⟩,trivial,h.1.2.2⟩
    · rintro ⟨⟨x,y⟩,z,w⟩ h
      simp only [mem_filter,mirror,shift,Prod.mk.injEq] at h
      exact Prod.ext rfl (Prod.ext h.2.2.1 rfl)
    · intros; rfl
  rw [hf,card_product,card_product,Nat.cast_mul,Nat.cast_mul,card_words _ _ hn]
  rfl

theorem axis_horizontal (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (reflections n k 0 : ℚ) = axisSum n k := by
  unfold reflections fixedPatches axisSum
  rw [Nat.cast_sum]
  refine sum_bij' (fun p _ => (p.1.1,p.2.1))
    (fun p _ => ((p.1,n-p.2),(p.2,n-p.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,spin,rev] at h ⊢
    omega
  · rintro ⟨a,c⟩ h
    simp [fixed,spin,rev] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,spin,rev] at h ⊢
    omega
  · intros; rfl
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,spin,rev] at h
    change _ = axisTerm n k (a,c)
    rw [show b=n-c by omega,show d=n-a by omega]
    exact axis_h_fiber n k a c (by omega) (by omega) (by omega) (by omega)

theorem axis_vertical (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (reflections n k 2 : ℚ) = axisSum n (n-k) := by
  unfold reflections fixedPatches axisSum
  rw [Nat.cast_sum]
  refine sum_bij' (fun p _ => (p.1.2,p.2.2))
    (fun p _ => ((n-p.1,p.1),(n-p.2,p.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,spin,rev] at h ⊢
    omega
  · rintro ⟨b,d⟩ h
    simp [fixed,spin,rev] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,spin,rev] at h ⊢
    omega
  · intros; rfl
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,spin,rev] at h
    change _ = axisTerm n (n-k) (b,d)
    rw [show a=n-b by omega,show c=n-d by omega]
    exact axis_v_fiber n k b d (by omega) (by omega) (by omega) (by omega)

end
end Rhombus.Corona
