import LocalConvex.Series

/-! The series of all permutations and convergence as an endpoint cap is removed. -/
namespace LocalConvex
noncomputable section
open List Cap Filter Topology
open scoped Classical

variable {k n : ℕ} {t u v : Cap} {q : ℝ}

@[simp] theorem count_zero (k : ℕ) : count k 0 = 1 := by
  have he : permutations k 0 = {[]} := by
    ext p
    rw [mem_permutations,Finset.mem_singleton]
    exact ⟨fun h => eq_nil_of_length_eq_zero h.length, fun e => by
      subst p; exact ⟨Perm.refl _,good_short (by decide)⟩⟩
  rw [count,he,Finset.card_singleton]

@[simp] theorem count_one (k : ℕ) : count k 1 = 1 := by
  have he : permutations k 1 = {[0]} := by
    ext p
    rw [mem_permutations,Finset.mem_singleton]
    constructor
    · intro h
      have hl := h.length
      have hz : 0 ∈ p := h.1.mem_iff.mpr (by simp)
      match p with
      | [] => simp at hl
      | [a] => simp at hz; simp [hz]
      | _ :: _ :: _ => simp at hl
    · rintro rfl
      exact ⟨Perm.refl _,good_short (by decide)⟩
  rw [count,he,Finset.card_singleton]

theorem count_le (hk : k ≤ 2) (n : ℕ) : count k n ≤ 2^n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 =>
    rw [cards_both hk,pow_succ,pow_succ]
    have := cards_le hk n free free free
    omega

theorem count_sum (hk : k ≤ 2) (h : 2*|q| < 1) :
    Summable fun n : ℕ => (count k n : ℝ)*q^n := by
  apply (summable_geometric_of_lt_one (by have := abs_nonneg q; linarith : 0 ≤ 2*|q|) h).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_le hk n) (pow_nonneg (abs_nonneg _) _)

theorem ordinary (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1) :
    F k q = 1 + q + 2*q*(T k free free free q - 1) := by
  have hs := count_sum hk (q:=q) (by rwa [abs_of_nonneg hq])
  have ht := (summable_nat_add_iff 1).mpr hs
  have hh : (fun n : ℕ => (count k (n+1+1) : ℝ)*q^(n+1+1)) =
      fun n => 2*q^2*((cards k (n+1) free free free : ℝ)*q^n) := by
    funext n
    rw [cards_both hk,Nat.cast_mul,Nat.cast_ofNat,pow_succ,pow_succ]
    ring
  unfold F T
  rw [hs.tsum_eq_zero_add,ht.tsum_eq_zero_add,hh,tsum_mul_left]
  simp only [Nat.zero_add,count_zero,count_one,Nat.cast_one,pow_zero,pow_one]
  ring

theorem D_le {p : List ℕ} (h : IsPerm k (n+1) p) : D p ≤ n := by
  match p with
  | [] | [_] => exact Nat.zero_le _
  | a :: b :: r =>
    have hb : b ∈ List.range (n+1) := h.1.mem_iff.mp (by simp)
    rw [mem_range] at hb
    simp only [D,need]
    omega

theorem cap_limit (hk : k ≤ 2) (hq : 0 ≤ q) (h : 2*q < 1)
    (t v : Cap) (a : ℕ) :
    Tendsto (fun j => T k t (bound (a+j)) v q) atTop (𝓝 (T k t free v q)) := by
  let f (j n : ℕ) := (cards k (n+1) t (bound (a+j)) v : ℝ)*q^n
  let g (n : ℕ) := (cards k (n+1) t free v : ℝ)*q^n
  have ht : ∀ n, Tendsto (fun j => f j n) atTop (𝓝 (g n)) := by
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n+1)] with j hj
    have hc : oriented k (n+1) t free v = oriented k (n+1) t (bound (a+j)) v := by
      ext p
      rw [mem_oriented,mem_oriented]
      by_cases hp : IsPerm k (n+1+1) p
      · have hb : D p ≤ a + j := by have := D_le hp; omega
        simp [pass,hb]
      · simp [hp]
    simp [f,g,cards,hc]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_tsum_of_dominated_convergence (f:=f) (g:=g)
      (summable_geometric_of_lt_one (by linarith : 0 ≤ 2*q) h) ht
      (.of_forall fun j n => cards_bound hk hq n t _ v)))

end
end LocalConvex
