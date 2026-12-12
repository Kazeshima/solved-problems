import Finch.Quad

namespace Finch

open Sieve

@[simp] theorem T_zero : T 0 = 0 := by simp [T,sites]

@[simp] theorem T_one : T 1 = 1 := by
  have he : quad 1 = ∅ := by
    ext ⟨x,y⟩
    simp only [quad,Set.mem_setOf,Set.mem_empty_iff_false,iff_false]
    rintro ⟨hx,_,h⟩
    have := bounds h
    omega
  simp [T,sites_card,he]

theorem T_mono : Monotone T := by
  intro m n h
  exact Set.ncard_le_ncard (fun _ hx => persists (by omega : (m:ℤ) ≤ n) hx)
    (sites_finite _)

theorem T_pos {n : ℕ} (hn : 0 < n) : 1 ≤ T n := by
  rw [← T_one]
  exact T_mono hn

theorem toothpick_rec {k j : ℤ} (g : Power k) (hj : 0 ≤ j) (hm : j ≤ 2*k) :
    (sites (2*k+j)).ncard + 1 = (sites (2*k)).ncard +
      2*(sites j).ncard + (sites (min (j+1) (2*k))).ncard := by
  have hk := g.pos
  have s := g.base.split hj (by omega : j ≤ 2*k+1)
  simp only [sites_card]
  rw [quad_size s g hm,north_card]
  simp only [if_pos (by omega : 2 ≤ 2*k), if_pos (by omega : 1 ≤ 2*k),
    if_pos (by omega : 2 ≤ 2*k+j), if_pos (by omega : 1 ≤ 2*k+j),
    if_pos (by omega : 1 ≤ min (j+1) (2*k))]
  by_cases h : 1 ≤ j
  · rw [if_pos h, if_pos (by omega : 2 ≤ min (j+1) (2*k))]
    split <;> omega
  · simp only [if_neg h, if_neg (by omega : ¬2 ≤ j),
      if_neg (by omega : ¬2 ≤ min (j+1) (2*k))]
    omega

theorem T_recur {r j : ℕ} (h : j ≤ 2^(r+1)) :
    T (2^(r+1)+j)+1 = T (2^(r+1)) + 2*T j + T (min (j+1) (2^(r+1))) := by
  rw [pow_succ'] at h ⊢
  have hm : (j:ℤ) ≤ 2*(2:ℤ)^r := by exact_mod_cast h
  unfold T
  push_cast
  exact toothpick_rec (Sieve.power r) (by omega) hm

theorem T_double (r : ℕ) : T (2^(r+1))+1 = 4*T (2^r) := by
  cases r with
  | zero =>
    have he : quad 2 = ∅ := by
      ext ⟨x,y⟩
      simp only [quad,Set.mem_setOf,Set.mem_empty_iff_false,iff_false]
      rintro ⟨hx,_,h⟩
      have := bounds h
      omega
    rw [pow_zero,T_one]
    norm_num [T,sites_card,he]
  | succ r =>
    have h := T_recur (r := r) (j := 2^(r+1)) le_rfl
    rw [min_eq_right (by omega),← two_mul,← pow_succ'] at h
    omega

end Finch
