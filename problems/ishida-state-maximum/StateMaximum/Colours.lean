import StateMaximum.Paths
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
Each row draws an integer below 2^K. The interval [2^j, 2^(j+1))
codes an insertion at step j+1. Counting the colourings compatible
with a trace is a product calculation. There is no random oracle
or assumption of independence in the formal statement.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Trace
variable {α : Type} [DecidableEq α] [Fintype α]
  {L : ℕ → Level α} {H A : Finset α} {T : Trace α} {K k j : ℕ}

def budget (C K g k : ℕ) :=
  ∑ i ∈ range k, (C + (K-i))*(g*2^i)

theorem budget_le (C g : ℕ) (hk : k ≤ K) :
    budget C K g k ≤ (C+2)*(g*2^K) := by
  have hr : ∀ i ≤ K, budget C K g i + (C+2+K)*g =
      (C+2+(K-i))*(g*2^i) := by
    intro i hi
    induction i with
    | zero => simp [budget]
    | succ i ih =>
      have he := ih (by omega)
      have hd : K-i = K-(i+1)+1 := by omega
      rw [budget,sum_range_succ,← budget,add_right_comm,he,hd,pow_succ]
      ring
  have hm : budget C K g k ≤ budget C K g K :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)
  have he := hr K le_rfl
  rw [Nat.sub_self,add_zero] at he
  omega

def colours (K : ℕ) : Finset (α → ℕ) :=
  Fintype.piFinset (fun _ => range (2^K))

def palette (K : ℕ) : ℕ → Trace α → α → Finset ℕ
  | 0,_,_ => range (2^K)
  | j+1,T,p => if p ∈ top T \ top T.tail then Ico (2^j) (2^(j+1))
      else palette K j T.tail p

def compatible (K j : ℕ) (T : Trace α) := Fintype.piFinset (palette K j T)

theorem palette_outside {p : α} (ht : T ∈ paths L H A j) (hp : p ∉ top T) :
    palette K j T p = range (2^K) := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    obtain ⟨V,hv,B,he,rfl⟩ := (mem_step L H A).mp ht
    rw [palette,if_neg (fun h => hp (mem_sdiff.mp h).1)]
    exact ih hv (fun h => hp (he.sub h))

omit [Fintype α] in
theorem palette_bound {p : α} (hj : j ≤ K) :
    palette K j T p ⊆ range (2^K) := by
  induction j generalizing T with
  | zero => exact Subset.rfl
  | succ j ih =>
    rw [palette]
    split
    · exact fun _ hx => mem_range.mpr ((mem_Ico.mp hx).2.trans_le
        (Nat.pow_le_pow_right (by decide) hj))
    · exact ih (by omega)

theorem compatible_subset (hj : j ≤ K) (T : Trace α) :
    compatible K j T ⊆ colours K :=
  Fintype.piFinset_subset _ _ (fun _ => palette_bound hj)

private theorem compatible_ratio (V : Trace α) (B : Finset α) (hj : j+1 ≤ K) :
    (compatible K j V).card ≤
    (compatible K (j+1) (B::V)).card * 2^((K-j)*(B \ top V).card) := by
  let D := B \ top V
  have he : (∏ p : α, (if p ∈ D then 2^(K-j) else 1 : ℕ)) = 2^((K-j)*D.card) := by
    rw [prod_ite,prod_const,prod_const,one_pow,mul_one,← pow_mul]
    have eq : univ.filter (fun p => p ∈ D) = D := by ext; simp
    rw [eq]
  rw [compatible,compatible,Fintype.card_piFinset,Fintype.card_piFinset,← he,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p _
  conv_rhs => rw [palette]
  simp only [top_cons,List.tail_cons,D]
  split
  · have hs : palette K j V p ⊆ range (2^K) := palette_bound (by omega)
    have hle := card_le_card hs
    rw [card_range] at hle
    rw [Nat.card_Ico,pow_succ,show 2^j*2-2^j = 2^j by omega,
      ← pow_add,Nat.add_sub_of_le (by omega)]
    exact hle
  · simp

theorem compatible_count (ht : T ∈ paths L H A j) (hj : j ≤ K) :
    (colours K : Finset (α → ℕ)).card ≤
      (compatible K j T).card * 2^(budget 0 K A.card j) := by
  induction j generalizing T with
  | zero => simp [budget,compatible,colours,palette]
  | succ j ih =>
    obtain ⟨V,hv,B,he,rfl⟩ := (mem_step L H A).mp ht
    have hstep := compatible_ratio V B hj
    have hle : (B \ top V).card ≤ A.card * 2^j := by
      rw [card_sdiff he.sub]
      have h := size hv
      have := he.grow
      omega
    have hb : (K-j)*(B \ top V).card ≤ (K-j)*(A.card * 2^j) :=
      Nat.mul_le_mul_left _ hle
    have hm := hstep.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
    refine le_trans (ih hv (by omega)) ?_
    conv_rhs => rw [budget,sum_range_succ,← budget,add_comm (budget _ _ _ _),zero_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul_right _ hm

end StateMaximum.Trace
