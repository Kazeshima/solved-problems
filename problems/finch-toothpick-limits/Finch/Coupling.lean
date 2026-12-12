import Finch.Average

namespace Finch

noncomputable section

def shifted (r n i : ℕ) : ℝ := A (min (n+i) (2^r))

theorem shifted_mono (r n : ℕ) {i j : ℕ} (h : i ≤ j) :
    shifted r n i ≤ shifted (r+1) n j := by
  unfold shifted
  rw [pow_succ']
  exact_mod_cast A_mono (show min (n+i) (2^r) ≤ min (n+j) (2*2^r) by omega)

theorem shifted_right (r j i : ℕ) :
    shifted (r+1) (2^r+j) i = 4^r+3*shifted r j i := by
  unfold shifted
  rw [pow_succ',show min (2^r+j+i) (2*2^r) = 2^r+min (j+i) (2^r) by omega,
    A_block (min_le_right _ _)]
  push_cast
  rfl

theorem avg_right (r j : ℕ) :
    avg (r+1) (shifted (r+1) (2^r+j)) =
      4^r+2*avg r (shifted r j)+avg r (shifted r (j+1)) := by
  have he : shifted (r+1) (2^r+j) = fun i => 4^r+3*shifted r j i :=
    funext (shifted_right r j)
  have he' : (fun i => shifted r j (i+1)) = shifted r (j+1) := by
    funext i
    unfold shifted
    rw [show j+(i+1) = j+1+i by omega]
  rw [he,avg_affine,avg,he']
  ring

theorem coupled {r n : ℕ} (hn : n ≤ 2^r) :
    (B n:ℝ) ≤ avg r (shifted r n) := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero] at hn
    interval_cases n <;> simp [avg,shifted]
  | succ r ih =>
    rw [pow_succ'] at hn
    by_cases hw : n ≤ 2^r
    · have h₁ := avg_mono r (f := shifted r n) (g := shifted (r+1) n)
        fun _ => shifted_mono r n le_rfl
      have h₂ := avg_mono r (f := shifted r n) (g := fun i => shifted (r+1) n (i+1))
        fun _ => shifted_mono r n (by omega)
      rw [avg]
      linarith [ih hw]
    by_cases he : n = 2*2^r
    · rw [he,←pow_succ',B_pow]
      have h : shifted (r+1) (2^(r+1)) = fun _ => (4:ℝ)^(r+1) := by
        funext i
        unfold shifted
        rw [min_eq_right (by omega),A_pow]
        push_cast
        rfl
      rw [h,avg_const]
      exact_mod_cast le_rfl
    obtain ⟨j,hj,hj',rfl⟩ : ∃ j, 0 < j ∧ j < 2^r ∧ n = 2^r+j :=
      ⟨n-2^r,by omega,by omega,by omega⟩
    rw [B_block hj hj',avg_right]
    push_cast
    linarith [ih hj'.le,ih (n := j+1) (by omega)]

end
end Finch
