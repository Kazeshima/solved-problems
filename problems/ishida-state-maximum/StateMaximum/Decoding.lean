import StateMaximum.Colours
import StateMaximum.Recovery

/-!
Upper bound the number of records at fixed S and roots. No
probabilistic library is needed. Count pairs of a trace and a
compatible colouring in two orders.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Trace
variable {α : Type} [DecidableEq α] [Fintype α]
  {L : ℕ → Level α} {H A S : Finset α} {T : Trace α}
  {K j k : ℕ} {c : α → ℕ}

def decoding (L : ℕ → Level α) (S A : Finset α) (c : α → ℕ) : ℕ → Finset (Trace α)
  | 0 => {[A]}
  | j+1 => (decoding L S A c j).biUnion (fun V =>
    ((L (j+1)).nextSets (top V) (S.filter (fun p => c p ∈ Ico (2^j) (2^(j+1))))).image
      (fun B => B::V))

theorem decoding_mem (ht : T ∈ paths L H A j) (hj : j ≤ K)
    (hs : H ∪ top T ⊆ S) (hc : c ∈ compatible K j T)
    (hf : ∀ p ∈ S, p ∉ H ∪ top T → 2^j ≤ c p) : T ∈ decoding L S A c j := by
  induction j generalizing T with
  | zero =>
    obtain ⟨_,rfl⟩ := (mem_zero L H A).mp ht
    simp [decoding]
  | succ j ih =>
    obtain ⟨V,hv,B,he,rfl⟩ := (mem_step L H A).mp ht
    have hu : H ∪ top V ⊆ S := (union_subset_union (Subset.refl H) he.sub).trans hs
    have hem : ∀ p ∈ B \ top V, c p ∈ Ico (2^j) (2^(j+1)) := by
      intro p hp
      have hm := Fintype.mem_piFinset.mp hc p
      simpa only [palette,top_cons,List.tail_cons,if_pos hp] using hm
    have hc' : c ∈ compatible K j V := by
      apply Fintype.mem_piFinset.mpr
      intro p
      by_cases hp : p ∈ B \ top V
      · rw [palette_outside hv (mem_sdiff.mp hp).2]
        exact Fintype.mem_piFinset.mp (compatible_subset hj _ hc) p
      · have hm := Fintype.mem_piFinset.mp hc p
        simpa only [palette,top_cons,List.tail_cons,if_neg hp] using hm
    have hf' : ∀ p ∈ S, p ∉ H ∪ top V → 2^j ≤ c p := by
      intro p hp hn
      obtain ⟨hh,hv'⟩ := not_or.mp (mt mem_union.mpr hn)
      by_cases hb : p ∈ B
      · exact (mem_Ico.mp (hem p (mem_sdiff.mpr ⟨hb,hv'⟩))).1
      · have h := hf p hp (by simp [hh,hb])
        exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) h
    rw [decoding]
    refine mem_biUnion.mpr ⟨V,ih hv (by omega) hu hc' hf',
      mem_image.mpr ⟨B,he.recover ?_ ?_,rfl⟩⟩
    · intro p hp
      exact mem_filter.mpr ⟨hs (mem_union_right _ (mem_sdiff.mp hp).1),hem p hp⟩
    · intro p hp
      obtain ⟨hs',hi⟩ := mem_filter.mp hp
      exact by_contra (fun hn => (not_lt_of_ge (hf p hs' hn)) (mem_Ico.mp hi).2)

theorem decoding_size (ht : T ∈ decoding L S A c j) :
    (top T).card ≤ A.card * 2^j := by
  induction j generalizing T with
  | zero =>
    simp [decoding] at ht
    subst T
    simp
  | succ j ih =>
    rw [decoding] at ht
    obtain ⟨V,hv,hm⟩ := mem_biUnion.mp ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hm
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    have hsub := mem_powerset.mp hd
    have hc := (card_le_card hsub).trans ((L (j+1)).candidates_card _ _)
    have h := ih hv
    rw [top_cons,pow_succ,← mul_assoc]
    exact (card_union_le _ _).trans (by omega)

theorem decoding_card (L : ℕ → Level α) (S A : Finset α) (c : α → ℕ) (k : ℕ) :
    (decoding L S A c k).card ≤ 2^(A.card*2^k) := by
  induction k with
  | zero =>
    simp [decoding]
    exact Nat.pow_pos (by decide : 0 < 2)
  | succ j ih =>
    let F := fun V => (L (j+1)).nextSets (top V)
      (S.filter (fun p => c p ∈ Ico (2^j) (2^(j+1))))
    rw [decoding]
    calc
      _ ≤ ∑ V ∈ decoding L S A c j, ((F V).image (fun B => B::V)).card := card_biUnion_le
      _ ≤ ∑ _V ∈ decoding L S A c j, 2^(A.card * 2^j) := by
        apply sum_le_sum
        intro V hv
        exact card_image_le.trans (((L (j+1)).nextSets_card (top V) _).trans
          (Nat.pow_le_pow_right (by decide) (decoding_size hv)))
      _ = (decoding L S A c j).card * 2^(A.card*2^j) := by simp
      _ ≤ _ := by
        rw [pow_succ 2 j,← mul_assoc A.card,mul_two, pow_add]
        exact Nat.mul_le_mul_right _ ih

/-- At fixed S and A, bound any finite family of paths whose original
market H can be recovered by deleting the final added set from S. -/
theorem record_count (L : ℕ → Level α) (S A : Finset α)
    (hk : k ≤ K) (F : Finset (Trace α))
    (hf : ∀ T ∈ F, ∃ H, T ∈ paths L H A k ∧ H ∪ top T = S) :
    F.card ≤ 2^(3*(A.card*2^K)) := by
  let D := A.card*2^K
  let C := (colours K : Finset (α → ℕ))
  let value := fun (T : Trace α) (c : α → ℕ) => (if c ∈ compatible K k T then 1 else 0 : ℕ)
  have hc : 0 < C.card := by
    change 0 < (colours K : Finset (α → ℕ)).card
    rw [colours,Fintype.card_piFinset]
    simp only [card_range,prod_const]
    exact Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    _ = ∑ _T ∈ F, C.card := by simp [Nat.mul_comm]
    _ ≤ ∑ T ∈ F, (∑ c ∈ C, value T c) * 2^(2*D) := by
      apply sum_le_sum
      intro T ht
      obtain ⟨H,hm,_⟩ := hf T ht
      have he : C.filter (fun c => c ∈ compatible K k T) = compatible K k T := by
        ext c
        rw [mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨compatible_subset hk T h,h⟩⟩
      unfold value
      rw [← sum_filter,he,sum_const]
      simp only [nsmul_eq_mul,mul_one]
      exact (compatible_count hm hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (budget_le 0 A.card hk)))
    _ ≤ (∑ _c ∈ C, 2^D) * 2^(2*D) := by
      rw [← sum_mul,sum_comm]
      apply Nat.mul_le_mul_right
      apply sum_le_sum
      intro c _
      have hsub : F.filter (fun T => c ∈ compatible K k T) ⊆ decoding L S A c k := by
        intro T ht
        obtain ⟨hm,hc'⟩ := mem_filter.mp ht
        obtain ⟨H,hp,he⟩ := hf T hm
        exact decoding_mem hp hk he.le hc' (fun p h hn => False.elim (hn (he.ge h)))
      unfold value
      rw [← sum_filter,sum_const]
      simp only [nsmul_eq_mul,mul_one]
      exact (card_le_card hsub).trans ((decoding_card L S A c k).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))))
    _ = _ := by
      change _ = C.card * 2^(3*D)
      rw [sum_const,nsmul_eq_mul,mul_assoc,← pow_add]
      congr 2
      omega

end StateMaximum.Trace
