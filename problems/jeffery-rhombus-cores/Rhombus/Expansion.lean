import Rhombus.Sectors

/-!
# The product expansion

For adjacent vertices the two free angles sum to strictly less than a full
turn. Their long-gap corrections cannot both be nonzero.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

private theorem product_identity (B a b c d i j k l : ℚ)
    (hij : i*j = 0) (hjk : j*k = 0) (hkl : k*l = 0) (hli : l*i = 0) :
    (B*a-i)*(B*b-j)*(B*c-k)*(B*d-l) =
      B^2 * (B^2*(a*b*c*d) - B*(i*b*c*d + j*c*d*a + k*d*a*b + l*a*b*c) +
        (i*b*k*d + j*c*l*a)) := by
  by_cases hi : i = 0
  · by_cases hk : k = 0
    · rw [hi,hk]
      ring
    · rw [(mul_eq_zero.mp hjk).resolve_right hk, (mul_eq_zero.mp hkl).resolve_left hk]
      ring
  · rw [(mul_eq_zero.mp hij).resolve_left hi, (mul_eq_zero.mp hli).resolve_right hi]
    ring

private theorem adjacent (n a b : ℕ) (h : a+b < 2*n) :
    correction n a * correction n b = 0 := by
  rcases (show a < n ∨ b < n by omega) with ha|hb
  · simp [correction,not_le_of_gt ha]
  · simp [correction,not_le_of_gt hb]

set_option maxHeartbeats 600000 in
private theorem normalized_product (n a b c d : ℕ) (hn : 2 ≤ n) (hs : a+b+c+d = 2*n)
    (hab : a+b < 2*n) (hbc : b+c < 2*n) (hcd : c+d < 2*n) (hda : d+a < 2*n) :
    16*(ways n a * ways n b * ways n c * ways n d) =
      (2^n)^2 * (w a*w b*w c*w d) -
      2^n * (correction n a*w b*w c*w d + correction n b*w c*w d*w a +
        correction n c*w d*w a*w b + correction n d*w a*w b*w c) +
      (correction n a*w b*correction n c*w d + correction n b*w c*correction n d*w a) := by
  let B : ℚ := 2^n
  have he : (2 : ℚ)^a * 2^b * 2^c * 2^d = B^2 := by
    rw [← pow_add, ← pow_add, ← pow_add, hs, mul_comm 2 n, pow_mul]
  have hB : B^4 ≠ 0 := by unfold B; positivity
  apply mul_left_cancel₀ hB
  calc
    _ = (B*(2*ways n a)) * (B*(2*ways n b)) * (B*(2*ways n c)) * (B*(2*ways n d)) := by
      ring
    _ = (2^a * 2^b * 2^c * 2^d) * ((B*w a-correction n a) * (B*w b-correction n b) *
          (B*w c-correction n c) * (B*w d-correction n d)) := by
      unfold B
      rw [ways_formula n a hn (by omega), ways_formula n b hn (by omega),
          ways_formula n c hn (by omega), ways_formula n d hn (by omega)]
      ring
    _ = _ := by
      rw [he, product_identity _ _ _ _ _ _ _ _ _
        (adjacent n a b hab) (adjacent n b c hbc) (adjacent n c d hcd) (adjacent n d a hda)]
      unfold B
      ring

theorem sector_product (n t u : ℕ) (hn : n = t+u)
    (p : Quad) (hp : p ∈ cores n t) :
    16*(ways n (p.2.2+t-p.1.1) * ways n (p.1.1+u-p.1.2) *
      ways n (p.1.2+t-p.2.1) * ways n (p.2.1+u-p.2.2)) =
    (2^n)^2 * noneLong t u p -
      2^n * (oneLong n t u p + oneLong n u t (spin 1 p) +
        oneLong n t u (spin 2 p) + oneLong n u t (spin 3 p)) +
      (twoLong n t u p + twoLong n u t (spin 1 p)) := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [mem_cores, show n-t = u by omega] at hp
  simp only [noneLong,base,if_pos hp.2.2.2.2.1,if_pos hp.2.2.2.2.2.1,
    if_pos hp.2.2.2.2.2.2.1,if_pos hp.2.2.2.2.2.2.2]
  exact normalized_product n (d+t-a) (a+u-b) (b+t-c) (c+u-d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem expanded (n t u : ℕ) (hn : n = t+u) :
    16 * total n t = (2^n)^2 * (∑ p ∈ cores n t, noneLong t u p)
      - 2^n * (2*(∑ p ∈ cores n t, oneLong n t u p) +
               2*(∑ p ∈ cores n u, oneLong n u t p))
      + ((∑ p ∈ cores n t, twoLong n t u p) + (∑ p ∈ cores n u, twoLong n u t p)) := by
  unfold total
  rw [show n-t = u by omega, mul_sum]
  calc
    _ = ∑ p ∈ cores n t, ((2^n)^2 * noneLong t u p -
      2^n * (oneLong n t u p + oneLong n u t (spin 1 p) +
        oneLong n t u (spin 2 p) + oneLong n u t (spin 3 p)) +
      (twoLong n t u p + twoLong n u t (spin 1 p))) :=
        sum_congr rfl (sector_product n t u hn)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      simp only [sum_add_distrib, sum_spin n t u hn, sum_spin_two, sum_spin_three n t u hn]
      ring

end
end Rhombus.Corona
