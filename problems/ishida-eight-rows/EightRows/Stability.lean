import StateMaximum.Tail

/-!
Quantitative form of the small-tail rigidity argument. A mixed
first choice supplies at least k-1 pairs and (k-2) times as many
pair-triple incidences. Small-market upper bounds enter separately.
-/

open Finset
open scoped Classical
noncomputable section

namespace EightRows

variable {α β : Type} [DecidableEq α] {E X S : Finset α}

def crossing (E : Finset α) (f : α → β) :=
  (powersetCard 2 E).filter fun S => ∃ p ∈ S, ∃ q ∈ S, f p ≠ f q

/-- A spanning tree of differently coloured pairs. -/
theorem crossing_min (f : α → β) {p q : α} (hp : p ∈ E) (hq : q ∈ E) (hd : f p ≠ f q) :
    E.card - 1 ≤ (crossing E f).card := by
  let edge := fun r => if f r = f p then ({r,q} : Finset α) else ({r,p} : Finset α)
  rw [← card_erase_of_mem hp]
  apply card_le_card_of_injOn edge
  · intro r hr
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    rw [crossing,mem_filter,mem_powersetCard]
    unfold edge
    split
    · rename_i h
      have h' : f r ≠ f q := fun he => hd (h.symm.trans he)
      have hrq : r ≠ q := mt (congrArg f) h'
      exact ⟨⟨insert_subset hr (singleton_subset_iff.mpr hq),by simp [hrq]⟩,r,by simp,q,by simp,h'⟩
    · rename_i h
      exact ⟨⟨insert_subset hr (singleton_subset_iff.mpr hp),by simp [hne]⟩,r,by simp,p,by simp,h⟩
  · intro r hr s hs heq
    have hrp := (mem_erase.mp hr).1
    have hsp := (mem_erase.mp hs).1
    have her : r ∈ edge s := by rw [← heq]; unfold edge; split <;> simp
    have hes : s ∈ edge r := by rw [heq]; unfold edge; split <;> simp
    by_cases h : f s = f p
    · by_cases h' : f r = f p
      · have : r ≠ q := fun H => hd (h'.symm.trans (congrArg f H))
        simpa [edge,h,this] using her
      · exact Eq.symm (by simpa [edge,h',hsp] using hes)
    · simpa [edge,h,hrp] using her

theorem pair_extensions (sub : X ⊆ E) (hx : X.card = 2) :
    ((powersetCard 3 E).filter (fun S => X ⊆ S)).card = E.card - 2 := by
  rw [← hx,← card_sdiff sub]
  symm
  apply card_bij (fun p _ => insert p X)
  · intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hp sub,by rw [card_insert_of_not_mem hn,hx]⟩,subset_insert _ _⟩
  · intro p hp q _ he
    have h : p ∈ insert q X := by rw [← he]; exact mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hp).2
  · intro S hs
    obtain ⟨hs,hxS⟩ := mem_filter.mp hs
    obtain ⟨hse,hc⟩ := mem_powersetCard.mp hs
    have h : (S \ X).card = 1 := by rw [card_sdiff hxS,hc,hx]
    obtain ⟨p,hp⟩ := card_eq_one.mp h
    have hp' : p ∈ S \ X := by simp [hp]
    obtain ⟨hps,hpx⟩ := mem_sdiff.mp hp'
    refine ⟨p,mem_sdiff.mpr ⟨hse hps,hpx⟩,?_⟩
    exact eq_of_subset_of_card_le (insert_subset hps hxS)
      (by rw [card_insert_of_not_mem hpx,hc,hx])

def hits (C : Finset (Finset α)) (S : Finset α) :=
  (C.filter (fun T => T ⊆ S)).card

theorem count_hits (C : Finset (Finset α)) (sub : C ⊆ powersetCard 2 E) (k : ℕ)
    (hk : k = 2 ∨ k = 3) :
    (∑ S ∈ powersetCard k E, hits C S) =
      C.card * (if k = 2 then 1 else E.card - 2) := by
  have incidences (D : Finset (Finset α)) (T : Finset α) :
      hits D T = ∑ U ∈ D, (if U ⊆ T then 1 else 0 : ℕ) := by
    simp [hits,← sum_filter]
  simp_rw [incidences]
  rw [sum_comm]
  have hc : ∀ a : ℕ, C.card * a = ∑ _T ∈ C, a := by intro a; simp [nsmul_eq_mul]
  rw [hc]
  apply sum_congr rfl
  intro T ht
  have hm := sub ht
  obtain ⟨he,hc⟩ := mem_powersetCard.mp hm
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  rcases hk with rfl | rfl
  · have h : (powersetCard 2 E).filter (fun S => T ⊆ S) = {T} := by
      ext S
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hs,hts⟩
        exact (eq_of_subset_of_card_le hts (by rw [(mem_powersetCard.mp hs).2,hc])).symm
      · rintro rfl
        exact ⟨hm,Subset.refl _⟩
    simp [h]
  · exact pair_extensions he hc

def atMostThree (C : Finset (Finset α)) (S : Finset α) :=
  if S.card = 2 ∨ S.card = 3 then hits C S else 0

def baseLoss (k : ℕ) :=
  (8-k)^(k-2) + (k-2)*(8-k)^(k-3)

theorem weighted_hits (C : Finset (Finset α)) (sub : C ⊆ powersetCard 2 E) :
    (∑ S ∈ E.powerset, (8-E.card)^(E.card-S.card) * atMostThree C S) =
      C.card * baseLoss E.card := by
  let part := fun k : ℕ => fun S : Finset α =>
    if S.card = k then (8-E.card)^(E.card-k) * hits C S else 0
  have split_credit (S : Finset α) :
      (8-E.card)^(E.card-S.card) * atMostThree C S = part 2 S + part 3 S := by
    unfold atMostThree part
    by_cases h : S.card = 2
    · simp [h]
    · by_cases h' : S.card = 3 <;> simp [h,h']
  have total (k : ℕ) (hk : k = 2 ∨ k = 3) :
      (∑ S ∈ E.powerset, part k S) =
        (8-E.card)^(E.card-k) * (C.card * (if k = 2 then 1 else E.card - 2)) := by
    have e : E.powerset.filter (fun S => S.card = k) = powersetCard k E := by
      ext S
      rw [mem_filter,mem_powersetCard,mem_powerset]
    unfold part
    rw [← sum_filter,e,← mul_sum,count_hits C sub k hk]
  simp_rw [split_credit]
  rw [sum_add_distrib,total 2 (Or.inl rfl),total 3 (Or.inr rfl)]
  simp only [↓reduceIte,show (3:ℕ) ≠ 2 by decide,mul_one,baseLoss,mul_add]
  ac_rfl

end EightRows
