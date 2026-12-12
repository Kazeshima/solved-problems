import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
A level partitions rows by target and orders each part by priority.
Within each part, mark the rows of H as separators. Two unmarked
rows occupy the same gap exactly when they have the same target
and the same number of marked predecessors.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum
variable {α : Type} [DecidableEq α]

structure Level (α : Type) where
  target : α → α
  rank : α → ℕ
  inj : ∀ {p q}, target p = target q → rank p = rank q → p = q

namespace Level
variable (L : Level α) (H U : Finset α) {W : Finset α} {p q : α}

def above (p q : α) : Prop := L.target q = L.target p ∧ L.rank p < L.rank q

def barriers (p : α) := H.filter (L.above p)

def gap (p : α) : Σ _ : α, ℕ := ⟨L.target p,(L.barriers H p).card⟩

def rivals (p : α) := U.filter (fun q => L.gap H q = L.gap H p ∧ L.rank p < L.rank q)

/-- Prune the first m members of U in every gap. -/
def prune (m : ℕ) := U.filter (fun p => m ≤ (L.rivals H U p).card)

omit [DecidableEq α] in
theorem gap_target (he : L.gap H q = L.gap H p) : L.target q = L.target p :=
  congrArg Sigma.fst he

omit [DecidableEq α] in
theorem no_barrier {r : α} (he : L.gap H q = L.gap H p)
    (hr : L.above p r) (hq : L.above r q) : r ∉ H := by
  intro hm
  have hsub : L.barriers H q ⊂ L.barriers H p := by
    constructor
    · intro a ha
      obtain ⟨hh,ht,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hh,ht.trans (L.gap_target H he),hr.2.trans (hq.2.trans hl)⟩
    · intro sub
      have h := (mem_filter.mp (sub (mem_filter.mpr ⟨hm,hr⟩))).2.2
      exact (not_lt_of_ge h.le) hq.2
  have hc : (L.barriers H q).card = (L.barriers H p).card :=
    congrArg (fun x : Σ _ : α, ℕ => x.2) he
  exact (card_lt_card hsub).ne hc

private def bins (W : Finset α) : Finset (Σ _ : α, ℕ) :=
  W.sigma (fun r => range ((H.filter (fun p => L.target p = r)).card+1))

private theorem bins_card (hw : ∀ p, L.target p ∈ W) :
    (L.bins H W).card = H.card + W.card := by
  have hm : Set.MapsTo L.target (↑H : Set α) (↑W : Set α) := fun p _ => hw p
  unfold bins
  rw [card_sigma]
  simp_rw [card_range]
  rw [sum_add_distrib,← card_eq_sum_card_fiberwise hm,sum_const]
  simp

private theorem mem_bins (hw : ∀ p, L.target p ∈ W) (p : α) :
    L.gap H p ∈ L.bins H W := by
  refine mem_sigma.mpr ⟨hw p,mem_range.mpr (Nat.lt_succ_of_le (card_le_card ?_))⟩
  intro x hx
  obtain ⟨h,ht,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,ht⟩

theorem prune_loss (hw : ∀ p, L.target p ∈ W) (m : ℕ) :
    (U \ L.prune H U m).card ≤ (H.card + W.card) * m := by
  let D := U \ L.prune H U m
  have hm : Set.MapsTo (L.gap H) (↑D : Set α) (↑(L.bins H W) : Set (Σ _ : α, ℕ)) :=
    fun p _ => L.mem_bins H hw p
  calc
    _ = ∑ i ∈ L.bins H W, (D.filter (fun p => L.gap H p = i)).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _i ∈ L.bins H W, m := by
      apply sum_le_sum
      intro i _
      let F := D.filter (fun p => L.gap H p = i)
      by_cases hn : F.Nonempty
      · obtain ⟨p,hp,hmin⟩ := exists_min_image F L.rank hn
        obtain ⟨hd,hpi⟩ := mem_filter.mp hp
        obtain ⟨hu,hno⟩ := mem_sdiff.mp hd
        have hlt : (L.rivals H U p).card < m :=
          lt_of_not_ge (fun h => hno (mem_filter.mpr ⟨hu,h⟩))
        have hsub : F.erase p ⊆ L.rivals H U p := by
          intro q hq
          obtain ⟨hne,hq⟩ := mem_erase.mp hq
          obtain ⟨hqd,hqi⟩ := mem_filter.mp hq
          have hg := hqi.trans hpi.symm
          exact mem_filter.mpr ⟨(mem_sdiff.mp hqd).1,hg,
            lt_of_le_of_ne (hmin q hq) (fun h => hne (L.inj (L.gap_target H hg) h.symm))⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem hp] at hc
        change F.card ≤ m
        omega
      · change F.card ≤ m
        rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
        exact Nat.zero_le _
    _ = _ := by simp [L.bins_card H hw]

end Level
end StateMaximum
