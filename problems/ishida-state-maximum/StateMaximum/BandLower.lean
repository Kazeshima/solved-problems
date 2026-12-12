import StateMaximum.Peak
import StateMaximum.Explicit

/-!
Comparison with the entire pointed-partition sum. A maximizing
index costs a factor of at most n+1, and averaging over permutation
supplies costs a factor of four.
-/

open StableMatching StateMaximum.RandomBlock
noncomputable section

namespace StateMaximum

def lossConstant : ℕ := 10000040010
def lowerConstant : ℕ := 2*lossConstant+3

private theorem peak_transfer {n h b L C : ℕ} (hb : 0 < b)
    (hc : (b+1)^(n-h) ≤ 8*n * b^(n-h))
    (hl : n.choose h * (b^((n-h)*L) * h^(n-h)) ≤ 4 * ((b+1)^((n-h)*L) * C)) :
    point n h ≤ 4 * (8*n)^L * C := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hb (n := (n-h)*L))
  have he : (b+1)^((n-h)*L) ≤ (8*n)^L * b^((n-h)*L) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left hc _
  calc
    _ = n.choose h * (b^((n-h)*L) * h^(n-h)) := by unfold point; ac_rfl
    _ ≤ _ := hl
    _ ≤ 4 * (((8*n)^L * b^((n-h)*L)) * C) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
    _ = _ := by ring

namespace Band
variable {n K h : ℕ} (B : Band n K)
include B

private theorem total_factor (hh : n ≤ width K*h) (hs : h ≤ n) :
    (n+1)*4*(8*n)^(levels h + 10000040000) ≤ n^(K+lowerConstant) := by
  have hn : 8 ≤ n := B.pow_low (a := 3) (by have := B.slack; omega)
  have he : levels h + 10000040000 ≤ K + lossConstant := by
    have := B.levels_le hh hs
    unfold lossConstant
    omega
  have hp : (8:ℕ)^K ≤ n := by
    rw [show (8:ℕ) = 2^3 by decide,← pow_mul]
    exact B.pow_low (by have := B.slack; omega)
  have hc : (n+1)*4 ≤ n^2 := by nlinarith
  calc
    _ ≤ n^2 * (8*n)^(K+lossConstant) :=
      Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) he)
    _ = n^2 * ((8^K * 8^lossConstant) * n^(K+lossConstant)) := by
      rw [mul_pow,pow_add (8:ℕ)]
    _ ≤ n^2 * ((n * n^lossConstant) * n^(K+lossConstant)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul hp (Nat.pow_le_pow_left hn _)))
    _ = _ := by
      rw [← pow_succ',← pow_add,← pow_add]
      exact congrArg (fun x : ℕ => n^x) (by unfold lowerConstant; omega)

theorem lower : ∃ I : Market n, pointed n ≤ n^(K+lowerConstant) * I.states.card := by
  obtain ⟨h,hs,hp,hi,hu⟩ := pointed_max n
  have hh := B.peak_large hp hi
  have hf := B.h_huge hh
  have W := log_window hf
  obtain ⟨I,hI⟩ := explicit_lower hs hf
  have hl := peak_transfer (Nat.zero_lt_one.trans W.cut_pos) (B.peak_cost hh hs hi) hI
  refine ⟨I,hu.trans ?_⟩
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (B.total_factor hh hs)

end Band
end StateMaximum
