import ConvexLarge.Buckets
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! The exact number of orderings in all bins, including the final
possibly incomplete bin. -/
namespace ConvexLarge
open List

variable {m n i x : ℕ}

theorem bucket_nodup (m n i : ℕ) : (bucket m i (range n)).Nodup := nodup_range.filter _

theorem mem_bin (hm : 0 < m) :
    x ∈ bucket m i (range n) ↔ x < n ∧ i*m ≤ x ∧ x < i*m+m := by
  rw [mem_bucket,mem_range]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have hl := Nat.div_add_mod x m
    rw [h,Nat.mul_comm] at hl
    have := Nat.mod_lt x hm
    omega
  exact fun h => Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul]; exact h.2)

theorem bucket_size (hm : 0 < m) (hi : i < n/m) :
    (bucket m i (range n)).length = m := by
  have hp : bucket m i (range n) ~ range' (i*m) m := by
    refine (perm_ext_iff_of_nodup (bucket_nodup _ _ _) (nodup_range' _)).mpr ?_
    intro x
    rw [mem_bin hm,mem_range'_1]
    have hn := (Nat.le_div_iff_mul_le hm).mp (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hn
    omega
  simpa using hp.length_eq

theorem last_size (hm : 0 < m) (n : ℕ) :
    (bucket m (n/m) (range n)).length = n%m := by
  have hp : bucket m (n/m) (range n) ~ range' (n/m*m) (n%m) := by
    refine (perm_ext_iff_of_nodup (bucket_nodup _ _ _) (nodup_range' _)).mpr ?_
    intro x
    rw [mem_bin hm,mem_range'_1]
    have hn := Nat.div_add_mod n m
    rw [Nat.mul_comm] at hn
    have := Nat.mod_lt n hm
    omega
  simpa using hp.length_eq

theorem bucket_empty (hi : n/m < i) : bucket m i (range n) = [] := by
  apply eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hl,he⟩ := mem_bucket.mp hx
  have := Nat.div_le_div_right (c:=m) (mem_range.mp hl).le
  omega

abbrev Bins (m n : ℕ) :=
  ∀ i : Fin (n/m+1), ↥(((bucket m i.val (range n)).permutations).toFinset)

theorem bins_card (hm : 0 < m) (n : ℕ) :
    Fintype.card (Bins m n) = m.factorial^(n/m) * (n%m).factorial := by
  unfold Bins
  rw [Fintype.card_pi,Fin.prod_univ_castSucc]
  have hc (i : Fin (n/m+1)) :
      Fintype.card ↥(((bucket m i.val (range n)).permutations).toFinset) =
        (bucket m i.val (range n)).length.factorial := by
    rw [Fintype.card_coe,toFinset_card_of_nodup
      (nodup_permutations _ (bucket_nodup _ _ _)), length_permutations]
  simp_rw [hc,Fin.coe_castSucc,Fin.val_last,last_size hm]
  have hh (i : Fin (n/m)) := bucket_size hm i.isLt
  simp [hh]

end ConvexLarge
