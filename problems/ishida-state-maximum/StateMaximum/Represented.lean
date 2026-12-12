import StateMaximum.Avoid

/-!
Product rule for a family of pairwise disjoint proposer groups. Every
group must be represented by at least one proposer with a positive
counter. In the applications the groups have different first receivers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (B : Agent n → ℕ) (K : Finset (Agent n))
  (C : Finset (Finset (Agent n))) (U G : Finset (Agent n))

def represented (X : History n) := ∀ G ∈ C, ¬ silent X G

private def included :=
  (I.prefixes B).filter (fun X => I.inactive B X = K ∧ represented C X ∧ silent X U)

private theorem update_group :
    (I.included B K (insert G C) U).card =
      (I.included B K C U).card - (I.included B K C (U ∪ G)).card := by
  have he : I.included B K (insert G C) U ∪ I.included B K C (U ∪ G) =
      I.included B K C U := by
    ext X
    have hg : silent X (U ∪ G) ↔ silent X U ∧ silent X G := by
      simp only [silent,forall_mem_union]
    simp only [mem_union,included,mem_filter,represented,forall_mem_insert,hg]
    tauto
  have hd : Disjoint (I.included B K (insert G C) U) (I.included B K C (U ∪ G)) := by
    apply disjoint_left.mpr
    intro X h h'
    have h1 := (mem_filter.mp h).2.2.1 G (mem_insert_self _ _)
    have h2 := (mem_filter.mp h').2.2.2
    exact h1 (fun p hp => h2 p (mem_union_right _ hp))
  rw [← he,card_union_of_disjoint hd,Nat.add_sub_cancel]

private theorem avoid_union :
    avoid K (U ∪ G) = avoid K U * avoid K G := by
  simp only [avoid,disjoint_union_right]
  split_ifs <;> simp_all

private theorem split_volume (hd : ∀ D ∈ C, Disjoint G D) (hu : Disjoint U G) :
    I.volume B K (univ \ (C.biUnion id ∪ U)) =
      I.volume B K G * I.volume B K (univ \ (C.biUnion id ∪ (U ∪ G))) := by
  let R := univ \ (C.biUnion id ∪ (U ∪ G))
  have hs : (univ \ (C.biUnion id ∪ U)) \ K = (G \ K) ∪ (R \ K) := by
    ext p
    have hn : p ∈ G → p ∉ C.biUnion id := by
      intro hp hm
      obtain ⟨D,hD,hpD⟩ := mem_biUnion.mp hm
      exact disjoint_left.mp (hd D hD) hp hpD
    have hv : p ∈ G → p ∉ U := fun hp hpU => disjoint_left.mp hu hpU hp
    simp only [mem_sdiff,mem_univ,mem_union,R]
    tauto
  have hd' : Disjoint (G \ K) (R \ K) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (mem_sdiff.mp (mem_sdiff.mp hp').1).2
      (mem_union_right _ (mem_union_right _ (mem_sdiff.mp hp).1))
  unfold volume
  rw [hs,prod_union hd']

private theorem included_formula (hb : ∀ p, 0 < B p)
    (hd : ∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D)
    (hu : ∀ A ∈ C, Disjoint U A) :
    (I.included B K C U).card =
      avoid K U * (∏ G ∈ C, (I.volume B K G - avoid K G)) *
        I.volume B K (univ \ (C.biUnion id ∪ U)) := by
  induction C using Finset.induction_on generalizing U with
  | empty => simpa [included,represented] using I.silent_formula B K U hb
  | @insert G C hn ih =>
    have hd' : ∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D :=
      fun A ha D hD => hd A (mem_insert_of_mem ha) D (mem_insert_of_mem hD)
    have hG : ∀ D ∈ C, Disjoint G D :=
      fun D hD => hd G (mem_insert_self _ _) D (mem_insert_of_mem hD)
        (fun h => hn (h.symm ▸ hD))
    have hu' : ∀ A ∈ C, Disjoint U A := fun A ha => hu A (mem_insert_of_mem ha)
    have hh : ∀ A ∈ C, Disjoint (U ∪ G) A :=
      fun A ha => disjoint_union_left.mpr ⟨hu' A ha,hG A ha⟩
    rw [I.update_group,ih U hd' hu',ih (U ∪ G) hd' hh,
      I.split_volume B K C U G hG (hu G (mem_insert_self _ _)),avoid_union,
      prod_insert hn,biUnion_insert,id_eq]
    rw [show G ∪ C.biUnion id ∪ U = C.biUnion id ∪ (U ∪ G) by ext; simp only [mem_union]; tauto]
    rw [Nat.sub_mul,Nat.mul_sub,Nat.sub_mul]
    congr 1 <;> ac_rfl

theorem represented_formula (hb : ∀ p, 0 < B p)
    (hd : ∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D) (hc : C.biUnion id = univ) :
    ((I.prefixes B).filter (fun X => I.inactive B X = K ∧ represented C X)).card =
      ∏ G ∈ C, (I.volume B K G - avoid K G) := by
  have he := I.included_formula B K C ∅ hb hd (by simp)
  simpa [included,silent,hc,avoid,volume] using he

theorem represented_total (hb : ∀ p, 0 < B p)
    (hd : ∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D) (hc : C.biUnion id = univ) :
    ((I.prefixes B).filter (represented C)).card =
      ∑ K ∈ (univ : Finset (Agent n)).powerset,
        ∏ G ∈ C, (I.volume B K G - avoid K G) := by
  have h : Set.MapsTo (I.inactive B) (↑((I.prefixes B).filter (represented C)))
      (↑(univ : Finset (Agent n)).powerset) :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro K _
  rw [← I.represented_formula B K C hb hd hc]
  congr 1
  ext X
  simp only [mem_filter]
  tauto

end StableMatching.Market
