import StateMaximum.Payment
import StateMaximum.Compressed

/-!
Insert the numerical thresholds in the unrestricted compression
bound. The exceptional fraction is at most n^(-K). The threshold
sum is linear in h times the dyadic scale 2^K.
-/

open Finset StableMatching
open scoped Classical
noncomputable section

namespace StateMaximum

def poolSize (k : ℕ) := 128 * 2^k
def cutoff (h k : ℕ) := (1024*h)*2^k

private theorem geom_two (k : ℕ) : ∑ i ∈ range k, 2^(i+1) ≤ 2*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem pool_sum (h k : ℕ) :
    h + (∑ i ∈ range k, (h+h) * poolSize (i+1)) ≤ cutoff h k := by
  simp only [poolSize,← mul_sum]
  have hu := Nat.mul_le_mul_left ((h+h)*128) (geom_two k)
  have he : h ≤ h*2^k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
  unfold cutoff
  linarith

theorem cutoff_sum (h K : ℕ) :
    (∑ i ∈ range K, cutoff h (i+1)) ≤ width K*h := by
  simp only [cutoff,← mul_sum,width]
  have hu := Nat.mul_le_mul_left (1024*h) (geom_two K)
  linarith only [hu,Nat.zero_le (h*2^K)]

theorem width_ok {K i : ℕ} (hi : i < K) :
    width K ≤ poolSize (i+1)*2^(5+(K-i)) := by
  rw [width_pow,poolSize,show (128:ℕ) = 2^7 by decide,← pow_add,← pow_add,
    show 7+(i+1)+(5+(K-i)) = K+13 by omega]

namespace Band
variable {n K h : ℕ} (B : Band n K) (I : Market n)
include B

theorem few (hh : n ≤ width K*h) :
    n^K * (I.excessSets h K (cutoff h)).card ≤ n.choose h := by
  have hh' := B.h_index hh
  let g := batch K
  let E := fun i => I.largeSets h (i+1) (cutoff h (i+1))
  let A := width K ^ g * 2^(11*(g*2^K))
  have he : ∀ i ∈ range K, (E i).card * h.choose g ≤
      (n * n^K) * ((n+1)*n.choose h * A) := by
    intro i hi
    have hu := mem_range.mp hi
    have hv := I.large_bound (K := K) (k := i+1) (g := g) (u := h)
      (b := cutoff h (i+1)) poolSize (by omega) (by omega) B.batch_small
      (by unfold cutoff; have : 0 < h := (by omega); positivity) (width_pos K) hh
      (fun j hj => width_ok (by omega)) (pool_sum h (i+1))
    refine hv.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_)
    · exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by have := B.n_big; omega) hu)
    · unfold A
      exact le_of_eq (mul_assoc _ _ _)
  have hcard : (I.excessSets h K (cutoff h)).card ≤ ∑ i ∈ range K, (E i).card :=
    card_biUnion_le
  have hg : g ≤ h := by have := B.h_batch hh; unfold g; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hg)
  calc
    _ ≤ n^K * (∑ i ∈ range K, (E i).card) * h.choose g :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)
    _ = n^K * (∑ i ∈ range K, (E i).card * h.choose g) := by rw [mul_assoc,sum_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum he)
    _ = n.choose h * (n^K * K * (n*n^K) * (n+1) * A) := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (B.blocks_payment hh)

end Band
end StateMaximum
