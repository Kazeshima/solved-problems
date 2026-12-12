import Rhombus.PatchBurnside
import Rhombus.Complement

/-!
# Half turns

Opposite fillings coincide. The two remaining free angles add up to n,
so their product weight is constant apart from the two endpoints.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

private theorem fixed_half {n k a b c d : ℕ} :
    ((a,b),(c,d)) ∈ fixed n k (spin 2) ↔
      (1 ≤ a ∧ a < n) ∧ (1 ≤ b ∧ b < n) ∧ a ≤ b+k ∧ b ≤ a+(n-k) ∧ c = a ∧ d = b := by
  simp [fixed,spin]
  omega

private theorem half_fiber (n k a b : ℕ) (hn : 2 ≤ n) :
    ((fiber n k (shift 2) ((a,b),(a,b))).card : ℚ) = ways n (b+k-a) * ways n (a+(n-k)-b) := by
  rw [← card_words n _ hn,← card_words n _ hn,← Nat.cast_mul,← card_product]
  congr 1
  refine card_bij' (fun w _ => w.1) (fun p _ => (p,p)) ?_ ?_ ?_ ?_
  · rintro ⟨p,q⟩ h
    simp [fiber,fills,shift] at h
    exact mem_product.mpr h.1.1
  · intro p h
    simp [fiber,fills,shift,h]
  · rintro ⟨p,q⟩ h
    simp [fiber,shift] at h ⊢
    exact h.2.2
  · intros; rfl

private theorem endpoint_left (n k : ℕ) (hn : k ≤ n) :
    ((fixed n k (spin 2)).filter fun z => z.2.2+k-z.1.1 = 0).card = n-k-1 := by
  let S := (fixed n k (spin 2)).filter fun z => z.2.2+k-z.1.1 = 0
  have he : S.card = (Icc 1 (n-k-1)).card := by
    refine card_bij' (fun z _ => z.1.2) (fun x _ => ((x+k,x),(x+k,x))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S,fixed,spin] at h ⊢
      omega
    · intro x h
      simp [S,fixed,spin] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S,fixed,spin] at h ⊢
      omega
    · intros; rfl
  simpa [Nat.card_Icc] using he

private theorem endpoint_right (n k : ℕ) (hn : k ≤ n) :
    ((fixed n k (spin 2)).filter fun z => z.1.1+(n-k)-z.1.2 = 0).card = k-1 := by
  let S := (fixed n k (spin 2)).filter fun z => z.1.1+(n-k)-z.1.2 = 0
  have he : S.card = (Icc 1 (k-1)).card := by
    refine card_bij' (fun z _ => z.1.1) (fun x _ => ((x,x+(n-k)),(x,x+(n-k)))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S,fixed,spin] at h ⊢
      omega
    · intro x h
      simp [S,fixed,spin] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S,fixed,spin] at h ⊢
      omega
    · intros; rfl
  simpa [Nat.card_Icc] using he

def half (n k : ℕ) : ℚ :=
  halfUnit n * (((n:ℚ)-1)^2 - tri k - tri ((n:ℚ)-k) + ((n:ℚ)-2)) - ((n:ℚ)-2)

theorem half_count (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (rotations n k 2 : ℚ) = half n k := by
  unfold rotations fixedPatches
  rw [Nat.cast_sum]
  calc
    _ = ∑ z ∈ fixed n k (spin 2),
        (halfUnit n + (if z.2.2+k-z.1.1 = 0 then halfUnit n-1 else 0) +
          (if z.1.1+(n-k)-z.1.2 = 0 then halfUnit n-1 else 0)) := by
      apply sum_congr rfl
      rintro ⟨⟨a,b⟩,c,d⟩ h
      obtain ⟨ha,hb,hc,hd,rfl,rfl⟩ := fixed_half.mp h
      rw [half_fiber n k c d (by omega)]
      exact ways_complement n (d+k-c) (c+(n-k)-d) (by omega) (by omega)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
      simp only [sum_const,nsmul_eq_mul,half_turn n k hk hn,
        endpoint_left n k (by omega),endpoint_right n k (by omega),
        Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ n-k),
        Nat.cast_sub (by omega : k ≤ n),Nat.cast_one]
      unfold half
      ring

end
end Rhombus.Corona
