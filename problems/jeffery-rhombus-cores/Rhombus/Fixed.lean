import Rhombus.Action

/-!
# Fixed sets for rotations and reflections

These are counts of fixed quadruples inside the literal four-inequality model.
The band and triangular-cut bijections do the arithmetic uniformly for every k.
-/

namespace Rhombus
open Finset DihedralGroup

def fixed (n k : ℕ) (f : Quad → Quad) : Finset Quad :=
  (cores n k).filter (fun p => f p = p)

@[simp] theorem fixed_identity (n k : ℕ) :
    fixed n k (spin 0) = cores n k := by
  ext p
  simp [fixed, spin]

/-- Fixed quadruples for a half turn are determined by two consecutive indices. -/
theorem half_turn (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ((fixed n k (spin 2)).card : ℚ) = ((n : ℚ)-1)^2 - tri k - tri ((n : ℚ)-k) := by
  let S := (box (n-1)).filter fun p => p.1 ≤ p.2 + k
  let T := band n (n-k)
  have hc : S.card = (band n k).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      simp [S] at h ⊢
      omega
    · rintro ⟨a,b⟩ h
      simp [S] at h ⊢
      omega
    · intros; rfl
    · intros; rfl
  have hu : S ∪ T = box (n-1) := by
    ext ⟨a,b⟩
    simp [S, T]
    omega
  have hi : (S ∩ T).card = (fixed n k (spin 2)).card := by
    refine card_bij' (fun p _ => (p,p)) (fun p _ => p.1) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      simp [S,T,fixed,spin] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S,T,fixed,spin] at h ⊢
      omega
    · intros; rfl
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [fixed,spin] at h ⊢
      omega
  have ht := card_union_add_card_inter S T
  rw [hc, hu, hi, card_box] at ht
  have h := congrArg (Nat.cast : ℕ → ℚ) ht
  simp only [T, Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    card_band n k (by omega), card_band n (n-k) (by omega),
    Nat.cast_sub (by omega : k ≤ n), sub_sub_cancel] at h
  linarith

theorem horizontal (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ((fixed n k (rev n)).card : ℚ) = (↑((n+k)/2 : ℕ) : ℚ)^2 - tri k := by
  rw [← card_cut ((n+k)/2) k hk (by omega)]
  congr 1
  refine card_bij' (fun p _ => (p.1.1,p.2.1))
    (fun p _ => ((p.1,n-p.2),(p.2,n-p.1))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,rev] at h ⊢
    omega
  · rintro ⟨a,c⟩ h
    simp [fixed,rev] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,rev] at h ⊢
    omega
  · intros; rfl

theorem vertical (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ((fixed n k (fun p => rev n (spin 2 p))).card : ℚ) =
      (↑((2*n-k)/2 : ℕ) : ℚ)^2 - tri ((n : ℚ)-k) := by
  rw [← Nat.cast_sub (by omega : k ≤ n), ← card_cut ((2*n-k)/2) (n-k) (by omega) (by omega)]
  congr 1
  refine card_bij' (fun p _ => (p.1.2,p.2.2))
    (fun p _ => ((n-p.1,p.1),(n-p.2,p.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,rev,spin] at h ⊢
    omega
  · rintro ⟨b,d⟩ h
    simp [fixed,rev,spin] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [fixed,rev,spin] at h ⊢
    omega
  · intros; rfl

theorem quarter_turn (n k : ℕ) : (fixed n k (spin 1)).card = n-1 := by
  have hc : (fixed n k (spin 1)).card = (Icc 1 (n-1)).card := by
    refine card_bij' (fun p _ => p.1.1) (fun a _ => ((a,a),(a,a))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [fixed,spin] at h ⊢
      omega
    · intro a h
      simp [fixed,spin] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [fixed,spin] at h ⊢
      omega
    · intros; rfl
  simpa [Nat.card_Icc] using hc

theorem three_quarters (n k : ℕ) : (fixed n k (spin 3)).card = n-1 := by
  rw [← quarter_turn n k]
  congr 1
  ext ⟨⟨a,b⟩,c,d⟩
  simp [fixed,spin]
  omega

theorem first_edge_axis (k : ℕ) :
    (fixed (2*k) k (fun p => rev (2*k) (spin 1 p))).card = 2*k-1 := by
  have hc : (fixed (2*k) k (fun p => rev (2*k) (spin 1 p))).card =
      (Icc 1 (2*k-1)).card := by
    refine card_bij' (fun p _ => p.1.2) (fun b _ => ((k,b),(k,2*k-b))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [fixed,spin,rev] at h ⊢
      omega
    · intro b h
      simp [fixed,spin,rev] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [fixed,spin,rev] at h ⊢
      omega
    · intros; rfl
  simpa [Nat.card_Icc] using hc

theorem second_edge_axis (k : ℕ) :
    (fixed (2*k) k (fun p => rev (2*k) (spin 3 p))).card = 2*k-1 := by
  have hc : (fixed (2*k) k (fun p => rev (2*k) (spin 3 p))).card =
      (Icc 1 (2*k-1)).card := by
    refine card_bij' (fun p _ => p.1.1) (fun a _ => ((a,k),(2*k-a,k))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [fixed,spin,rev] at h ⊢
      omega
    · intro a h
      simp [fixed,spin,rev] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [fixed,spin,rev] at h ⊢
      omega
    · intros; rfl
  simpa [Nat.card_Icc] using hc

end Rhombus
