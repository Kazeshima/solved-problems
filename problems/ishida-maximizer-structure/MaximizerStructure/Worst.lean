import MaximizerStructure.Targets
import StateMaximum.Designations

/-!
When all first choices coincide, take the second choice of the
least preferred first bidder. Apart from the empty history and
this first bid alone, every history can be mapped to one containing
both destinations. Each image has at most three preimages.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a b e f : Event n} {T X : History n}

theorem first_iff_position : e ∈ I.first ↔ I.position e = 1 := by
  constructor
  · intro he
    obtain ⟨t,ht⟩ := I.position_exists e.1 0 (Nat.zero_lt_of_lt e.1.isLt)
    by_cases h : e = (e.1,t)
    · exact (congrArg I.position h).trans ht
    · have hlt := I.position_strict (first_earlier (f := (e.1,t)) he rfl h)
      have := I.position_pos e
      omega
  · intro h
    apply mem_first.mpr
    rintro ⟨a,ha⟩
    have := I.position_strict ha
    have := I.position_pos a
    omega

theorem second_ready (hb : I.position b = 2) (he : e ∈ I.first)
    (hp : e.1 = b.1) (hbe : I.Beats a e)
    (hm : e ∈ X) (hn : a ∈ X) : I.Ready X b := by
  intro c hc
  have hc' : c ∈ I.first := by
    apply first_iff_position.mpr
    have := I.position_strict hc
    have := I.position_pos c
    omega
  have heq := first_unique hc' he (hc.1.trans hp.symm)
  subst c
  exact ⟨hm,a,hn,hbe⟩

def together (I : Market n) (e : Event n) : Finset (History n) :=
  I.states.filter (fun X => ∃ a ∈ I.first, a ∈ X ∧ a ≠ e)

theorem together_large (I : Market n) (e : Event n) :
    I.states.card ≤ (I.together e).card + 2 := by
  have hsub : I.states ⊆ I.together e ∪ {∅,{e}} := by
    intro X hx
    by_cases ht : X ∈ I.together e
    · exact mem_union_left _ ht
    have hr := mem_states.mp hx
    have hall : ∀ a ∈ I.first, a ∈ X → a = e :=
      fun a ha hm => by_contra fun hn => ht (mem_filter.mpr ⟨hx,a,ha,hm,hn⟩)
    have hsub : X ⊆ {e} := by
      intro c hc
      obtain ⟨a,ha,hac⟩ := I.first_one c.1
      by_cases he : a = c
      · subst c
        exact mem_singleton.mpr (hall a ha hc)
      obtain ⟨hm,g,hg,hga⟩ := hr.previous hc a (first_earlier ha hac he)
      obtain ⟨b,hb,hbg⟩ := I.first_one g.1
      have hb' : b ∈ X := by
        by_cases h : b = g
        · exact h.symm ▸ hg
        · exact (hr.previous hg _ (first_earlier hb hbg h)).1
      have hbg' : b = a := (hall b hb hb').trans (hall a ha hm).symm
      have heq := Prod.ext (hbg.symm.trans (congrArg Prod.fst hbg')) hga.1
      exact False.elim (hga.2.ne (congrArg I.keep heq.symm))
    apply mem_union_right
    by_cases hn : X = ∅
    · exact mem_insert.mpr (.inl hn)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr
        (eq_of_subset_of_card_le hsub (by simpa using card_pos.mpr (nonempty_iff_ne_empty.mpr hn)))))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_insert_le _ _).trans (by simp)) _))

theorem together_second (he : e ∈ I.first) (hb : I.position b = 2) (hp : e.1 = b.1)
    (hbeat : ∀ a ∈ I.first, a ≠ e → I.Beats a e) :
    I.states.card ≤ 3 * (visits (visits I.states e.2) b.2).card + 2 := by
  let D := I.together e
  let A := D.filter (fun X => b ∉ X)
  let B := A.filter (fun X => e ∈ X)
  let C := D.filter (fun X => b ∈ X)
  have hc : ∀ X ∈ A, insert e X ∈ A := by
    intro X hx
    obtain ⟨ha,hb'⟩ := mem_filter.mp hx
    obtain ⟨hx,a,ha,hm,hn⟩ := mem_filter.mp ha
    have hne : b ≠ e := fun h => by have := first_iff_position.mp he; subst b; omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨close_first he hx,
      a,ha,mem_insert_of_mem hm,hn⟩,by simp [hne,hb']⟩
  have hu : A.card ≤ 2 * B.card := by
    have h := avoiding_half A e hc
    have hc' : B.card + (A.filter (fun X => e ∉ X)).card = A.card :=
      filter_card_add_filter_neg_card_eq_card (s := A) (fun X => e ∈ X)
    omega
  have hv : B.card ≤ C.card := by
    apply card_le_card_of_injOn (insert b)
    · intro X hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      obtain ⟨hx,a,ha,ha',hne⟩ := mem_filter.mp hx
      have hr := second_ready hb he hp (hbeat _ ha hne) hm ha'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_states.mpr (.step (mem_states.mp hx) hn hr),
        a,ha,mem_insert_of_mem ha',hne⟩,mem_insert_self _ _⟩
    · intro X hx Y hy heq
      have eq := congrArg (fun Z : History n => Z.erase b) heq
      simpa only [erase_insert (mem_filter.mp (mem_filter.mp hx).1).2,
        erase_insert (mem_filter.mp (mem_filter.mp hy).1).2] using eq
  have hs : C ⊆ visits (visits I.states e.2) b.2 := by
    intro X hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    have hh := (mem_filter.mp hx).1
    have hn : e ≠ b := fun h => by have := first_iff_position.mp he; subst b; omega
    have hg := ((mem_states.mp hh).previous hm _ (first_earlier he hp hn)).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,mem_image_of_mem _ hg⟩,mem_image_of_mem _ hm⟩
  have hw : C.card + A.card = D.card := filter_card_add_filter_neg_card_eq_card (s := D) (fun X => b ∈ X)
  have hx : I.states.card ≤ D.card + 2 := I.together_large e
  have := card_le_card hs
  omega

end StableMatching.Market
