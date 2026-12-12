import NoGap.Classification
import NoGap.Lower
import NoGap.Capacity

/-!
# No gaps for aligned two-run sources

The interior degrees are witnessed by words with a contiguous alternating
factor. We prove their exact degree by counting descents of that factor.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v w : List α} {k n p q c d : Nat}

def zig (x y : α) : Nat → List α
  | 0 => []
  | k+1 => y::x::zig x y k

theorem zig_lower [DecidableEq α] (x y : α) (k : Nat) :
    k ≤ drops x y (zig x y k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [zig,drops,drops]
    simp
    omega

theorem zig_left (x y : α) (a l r : List α) (k : Nat) (hk : 0 < k) :
    Insert k (a++run y k) (l++run x k++r) (l++a++zig x y k++r) := by
  induction k generalizing a l with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [zig] using one l ([x]++r) (a++[y])
    | succ k =>
      have hh := Insert.step l (a++[y]) (ih [] [x] (Nat.succ_pos k))
      rw [zig,run_succ y (k+1),run_succ x (k+1)]
      simpa using hh

theorem zig_right (x y : α) (a l r : List α) (k : Nat) (hk : 0 < k) :
    Insert k (run x k++a) (l++run y k++r) (l++zig x y k++a++r) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [zig] using one (l++[y]) r ([x]++a)
    | succ k =>
      have hh := Insert.step (l++[y]) [x] (ih [] (Nat.succ_pos k))
      rw [zig,run_succ y (k+1),run_succ x (k+1)]
      simpa using hh

theorem exact_zig (l r : List α) (hxy : x ≠ y) (hu : Ordered x y u)
    (hv : Ordered x y v) (hk : 0 < k) (h : Insert k u v (l++zig x y k++r)) :
    Exact k u v (l++zig x y k++r) := by
  classical
  refine ⟨hk,h,fun j _ hj => ?_⟩
  exact Nat.le_trans (zig_lower x y k) (Nat.le_trans (drops_middle x y l _ r) (lower hj hu hv hxy))

theorem aligned_witness (hxy : x ≠ y) (hk : 0 < k)
    (hle : k ≤ max (min q c) (min p d)) :
    Attained (run x p++run y q) (run x c++run y d) k := by
  have hu : Ordered x y (run x p++run y q) := ⟨p,q,rfl⟩
  have hv : Ordered x y (run x c++run y d) := ⟨c,d,rfl⟩
  rcases (show (k ≤ q ∧ k ≤ c) ∨ (k ≤ p ∧ k ≤ d) by omega) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · let a := run x p++run y (q-k)
    let l := run x (c-k)
    refine ⟨_,exact_zig (l++a) (run y d) hxy hu hv hk ?_⟩
    have hh := zig_left x y a l (run y d) k hk
    unfold a l at *
    rw [List.append_assoc (run x p), ← run_add, ← run_add, Nat.sub_add_cancel h₁,
      Nat.sub_add_cancel h₂] at hh
    exact hh
  · let a := run x (p-k)++run y q
    let r := run y (d-k)
    refine ⟨_,exact_zig (run x c) (a++r) hxy hu hv hk ?_⟩
    have hh := zig_right x y a (run x c) r k hk
    unfold a r at *
    rw [← List.append_assoc (run x k), List.append_assoc (run x c) (run y k),
      ← run_add, ← run_add, Nat.add_sub_of_le h₁, Nat.add_sub_of_le h₂,
      List.append_assoc (_++zig x y k)] at hh
    exact hh

theorem aligned_interval (hxy : x ≠ y)
    (h : Attained (run x p++run y q) (run x c++run y d) n) :
    ∀ k, 0 < k → k ≤ n → Attained (run x p++run y q) (run x c++run y d) k := by
  classical
  intro k hk hkn
  by_cases he : k = n
  · subst k
    exact h
  obtain ⟨w, hw⟩ := h
  have hh := source_bound hxy hw
  exact aligned_witness hxy hk (by omega)

end Hughes.Gap
