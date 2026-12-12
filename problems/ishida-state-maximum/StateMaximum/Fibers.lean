import StateMaximum.Table
import StateMaximum.Decoding

/-!
For fixed enlarged restriction S, all roots lie among the rows that
pass the leading block. For fixed S and roots, project a table row
to its trace and invoke the colouring bound.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
open StateMaximum
variable {n h k g b K M : ℕ} (I : Market n) {H A W S : Finset (Agent n)}

def column (h k b g : ℕ) (S : Finset (Agent n)) :=
  (I.records h k b g).filter (fun e => enlarged e = S)

theorem column_data {e : Entry n} (he : e ∈ I.column h k b g S) :
    e.1.card = h ∧ e.2.1.card = g ∧
    e.2.2 ∈ Trace.paths (I.levels h) e.1 e.2.1 k ∧
    Trace.top e.2.2 ⊆ I.frontier (h-k) e.1 \ e.1 ∧
    enlarged e = S := by
  obtain ⟨hm,hs⟩ := mem_filter.mp he
  obtain ⟨hl,ha,ht,hu⟩ := I.mem_records.mp hm
  exact ⟨(mem_powersetCard.mp (mem_filter.mp hl).1).2,ha,ht,hu,hs⟩

theorem column_size {e : Entry n} (he : e ∈ I.column h k b g S) :
    S.card = h + (Trace.top e.2.2).card ∧ (Trace.top e.2.2).card ≤ g*2^k := by
  obtain ⟨hh,ha,ht,_,hs⟩ := I.column_data he
  rw [← hs,enlarged,card_union_of_disjoint (Trace.off ht).symm,hh,← ha]
  exact ⟨rfl,Trace.size ht⟩

private theorem fixed_count (hk : k ≤ K) :
    ((I.column h k b g S).filter (fun e => e.2.1 = A)).card ≤ 2^(3*(g*2^K)) := by
  let F := (I.column h k b g S).filter (fun e => e.2.1 = A)
  let f := fun e : Entry n => e.2.2
  have hf : ∀ T ∈ F.image f, ∃ H, T ∈ Trace.paths (I.levels h) H A k ∧ H ∪ Trace.top T = S := by
    intro T ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,ha⟩ := mem_filter.mp he
    obtain ⟨_,_,ht',_,hs⟩ := I.column_data hm
    rw [← ha]
    exact ⟨e.1,ht',hs⟩
  have hinj : Set.InjOn f (↑F : Set (Entry n)) := by
    intro e he e' he' h
    obtain ⟨hm,ha⟩ := mem_filter.mp he
    obtain ⟨hm',ha'⟩ := mem_filter.mp he'
    obtain ⟨_,_,ht,_,hs⟩ := I.column_data hm
    obtain ⟨_,_,ht',_,hs'⟩ := I.column_data hm'
    change e.2.2 = e'.2.2 at h
    have hh : e.1 = e'.1 := by
      have he := Trace.recover_base ht
      have he' := Trace.recover_base ht'
      change enlarged e \ Trace.top e.2.2 = e.1 at he
      change enlarged e' \ Trace.top e'.2.2 = e'.1 at he'
      rw [hs,h] at he
      rw [hs'] at he'
      exact he.symm.trans he'
    exact Sigma.ext hh (heq_of_eq (Sigma.ext (ha.trans ha'.symm) (heq_of_eq h)))
  by_cases hn : F.Nonempty
  · obtain ⟨e,he⟩ := hn
    obtain ⟨hm,ha⟩ := mem_filter.mp he
    have heq : A.card = g := by rw [← ha]; exact (I.column_data hm).2.1
    have hc := Trace.record_count (I.levels h) S A hk (F.image f) hf
    rw [heq,card_image_of_injOn hinj] at hc
    exact hc
  · change F.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

variable {I}

theorem Initial.column_count (hw : I.Initial W) (hk : k ≤ K) (hn : k ≤ W.card) :
    (I.column W.card k b g S).card ≤ 2^(4*(g*2^K)) := by
  let F := I.column W.card k b g S
  let R := S ∩ I.frontier W.card S
  have hw' : W.card ≤ n := by simpa using card_le_univ W
  have hm : Set.MapsTo (fun e : Entry n => e.2.1) (↑F : Set (Entry n))
      (↑R.powerset : Set (Finset (Agent n))) := by
    intro e he
    obtain ⟨_,_,ht,hu,hs⟩ := I.column_data he
    apply mem_powerset.mpr
    unfold R
    rw [← hs]
    exact I.force_roots hw' hn ht hu
  by_cases hf : F.Nonempty
  · obtain ⟨e,he⟩ := hf
    obtain ⟨hs,ht⟩ := I.column_size he
    have hr : R.card ≤ g*2^K := by
      rw [show R.card = S.card - W.card from hw.spill_count S,hs,Nat.add_sub_cancel_left]
      exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
    let D := g * 2^K
    change F.card ≤ 2^(4*D)
    rw [card_eq_sum_card_fiberwise hm]
    calc
      _ ≤ ∑ _A ∈ R.powerset, 2^(3*D) := sum_le_sum (fun _ _ => I.fixed_count hk)
      _ = 2^R.card * 2^(3*D) := by simp
      _ ≤ 2^D * 2^(3*D) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)
      _ = _ := by rw [← pow_add]; congr 1; omega
  · change F.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hf,card_empty]
    exact Nat.zero_le _

end StableMatching.Market
