import EightRows.Projection
import EightRows.Occupied

/-!
For a fixed projected history, bound the number of lifts by counting
sets of additional outside visitors. With returning rows this set
cannot be empty. Without them one can sum the nonempty choices over
the permitted colours.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {W K J : Finset (Agent n)}
  {X Y Z : History n} {p c : Agent n} {colour : Agent n → Agent n}

def visits (W : Finset (Agent n)) (X : History n) :=
  (X.filter (fun e => e.2 ∉ W)).image Prod.fst

theorem mem_visits : p ∈ visits W X ↔ ∃ r ∉ W, (p,r) ∈ X := by
  constructor
  · intro hp
    obtain ⟨⟨a,r⟩,he,h⟩ := mem_image.mp hp
    obtain ⟨he,hr⟩ := mem_filter.mp he
    change a = p at h
    exact ⟨r,hr,h ▸ he⟩
  · rintro ⟨r,hr,h⟩
    exact mem_image.mpr ⟨(p,r),mem_filter.mpr ⟨h,hr⟩,rfl⟩

def returns (I : Market n) (W : Finset (Agent n)) (X : History n) :=
  univ.filter (fun p => ∃ c ∉ W, I.returnsAfter X c p)

theorem Reach.visit_of_return (hx : I.Reach X) (hp : p ∈ I.returns W X) :
    p ∈ visits W X := by
  obtain ⟨_,r,hr,e,hx',he⟩ := mem_filter.mp hp
  exact mem_visits.mpr ⟨r,hr,(hx.previous hx' _ he).1⟩

theorem Reach.return_of_projected_holder (hx : I.Reach X) (hp : p ∈ visits W X)
    (hh : p ∈ (I.front W).holders (inside W X)) : p ∈ I.returns W X := by
  obtain ⟨r,hr,hpr⟩ := mem_visits.mp hp
  obtain ⟨e,he,hpe⟩ := mem_image.mp hh
  obtain ⟨he,hw⟩ := projected_held.mp he
  refine mem_filter.mpr ⟨mem_univ _,r,hr,e,held_subset he,hpe.symm,?_⟩
  rcases lt_trichotomy (I.ask (p,r)) (I.ask e) with h | h | h
  · exact h
  · have heq : r = e.2 := congrArg Prod.snd (I.ask_inj hpe.symm h)
    exact False.elim (hr (heq.symm ▸ hw))
  · exact False.elim ((mem_held.mp he).2 (hx.previous hpr _ ⟨hpe,h⟩).2)

/-- Conditions common to the lifts of one projected history Y, with
inactive set K, returning rows J and at most one colour visited. -/
structure Lift (I : Market n) (W K J : Finset (Agent n)) (colour : Agent n → Agent n)
    (Y X : History n) : Prop where
  reach : I.Reach X
  proj : inside W X = Y
  ret : I.returns W X = J
  inactive : visits W X ⊆ K
  label : ∀ e ∈ X, e.2 ∉ W → colour e.1 = e.2
  mono : ∀ p ∈ visits W X, ∀ q ∈ visits W X, colour p = colour q

def optionalRows (I : Market n) (W K J : Finset (Agent n)) (colour : Agent n → Agent n)
    (Y : History n) (c : Agent n) :=
  (K \ ((I.front W).holders Y ∪ J)).filter (fun p => colour p = c)

namespace Lift

variable (hx : I.Lift W K J colour Y X)

include hx

theorem covered (hp : p ∈ J) : p ∈ visits W X :=
  hx.reach.visit_of_return (hx.ret.symm ▸ hp)

theorem outside (hp : p ∈ visits W X) : colour p ∉ W := by
  obtain ⟨r,hr,hpr⟩ := mem_visits.mp hp
  rw [show colour p = r from hx.label _ hpr hr]
  exact hr

theorem injective (hz : I.Lift W K J colour Y Z)
    (he : visits W X \ J = visits W Z \ J) : X = Z := by
  have eq : visits W X = visits W Z := by
    have h1 : J ⊆ visits W X := fun _ h => hx.covered h
    have h2 : J ⊆ visits W Z := fun _ h => hz.covered h
    rw [← sdiff_union_of_subset h1, he, sdiff_union_of_subset h2]
  ext e
  by_cases hw : e.2 ∈ W
  · have hi : inside W X = inside W Z := hx.proj.trans hz.proj.symm
    simpa [inside,hw] using (show e ∈ inside W X ↔ e ∈ inside W Z by rw [hi])
  constructor
  · intro hm
    have hv : e.1 ∈ visits W Z := eq ▸ mem_visits.mpr ⟨e.2,hw,hm⟩
    obtain ⟨r,hr,her⟩ := mem_visits.mp hv
    have h : r = e.2 := (hz.label _ her hr).symm.trans (hx.label _ hm hw)
    simpa [h] using her
  · intro hm
    have hv : e.1 ∈ visits W X := eq.symm ▸ mem_visits.mpr ⟨e.2,hw,hm⟩
    obtain ⟨r,hr,her⟩ := mem_visits.mp hv
    have h : r = e.2 := (hx.label _ her hr).symm.trans (hz.label _ hm hw)
    simpa [h] using her

theorem optional_subset (hp : p ∈ visits W X) :
    visits W X \ J ⊆ I.optionalRows W K J colour Y (colour p) := by
  intro q hq
  obtain ⟨hq,hj⟩ := mem_sdiff.mp hq
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx.inactive hq,?_⟩,hx.mono _ hq _ hp⟩
  intro h
  rcases mem_union.mp h with hh | hh
  · rw [← hx.proj] at hh
    exact hj (hx.ret ▸ hx.reach.return_of_projected_holder hq hh)
  · exact hj hh

theorem optional_nonempty (hp : p ∈ J) : (visits W X \ J).Nonempty := by
  rw [← hx.ret] at hp
  obtain ⟨_,r,hr,hp⟩ := mem_filter.mp hp
  obtain ⟨q,hq,hn,_⟩ := hx.reach.outside_winner hr hp
  refine ⟨q,mem_sdiff.mpr ⟨mem_visits.mpr ⟨r,hr,hq⟩,?_⟩⟩
  intro hj
  rw [← hx.ret] at hj
  obtain ⟨_,s,hs,hs'⟩ := mem_filter.mp hj
  have h : s = r := by
    obtain ⟨e,he,he'⟩ := hs'
    have hm := (hx.reach.previous he _ he').1
    exact (hx.label _ hm hs).symm.trans (hx.label _ hq hr)
  exact hn (h ▸ hs')

end Lift

variable {F : Finset (History n)}

private theorem card_nonempty_subsets (A : Finset (Agent n)) :
    (A.powerset.erase ∅).card = 2^A.card - 1 := by
  rw [card_erase_of_mem (by simp),card_powerset]

/-- If someone returns, the colour is known and at least one other
visitor must remain. -/
theorem lifts_returning (hf : ∀ X ∈ F, I.Lift W K J colour Y X) (hp : p ∈ J) :
    F.card ≤ 2^(I.optionalRows W K J colour Y (colour p)).card - 1 := by
  rw [← card_nonempty_subsets]
  apply card_le_card_of_injOn (fun X => visits W X \ J)
  · intro X hX
    have hx := hf X hX
    exact mem_erase.mpr ⟨(hx.optional_nonempty hp).ne_empty,
      mem_powerset.mpr (hx.optional_subset (hx.covered hp))⟩
  · intro X hX Z hZ he
    exact (hf X hX).injective (hf Z hZ) he

/-- Without returns, add the empty visitor set once and sum all
nonempty possibilities over colours. -/
theorem lifts_plain (hf : ∀ X ∈ F, I.Lift W K ∅ colour Y X) :
    F.card ≤ 1 + ∑ c ∈ univ \ W, (2^(I.optionalRows W K ∅ colour Y c).card - 1) := by
  let g := fun c => (I.optionalRows W K ∅ colour Y c).powerset.erase ∅
  let A := (univ \ W).biUnion g
  calc
    _ ≤ (insert ∅ A).card := by
      apply card_le_card_of_injOn (visits W)
      · intro X hX
        have hx := hf X hX
        rcases (visits W X).eq_empty_or_nonempty with h | ⟨p,hp⟩
        · exact mem_insert.mpr (.inl h)
        have hs := hx.optional_subset hp
        rw [sdiff_empty] at hs
        exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨colour p,
          mem_sdiff.mpr ⟨mem_univ _,hx.outside hp⟩,
          mem_erase.mpr ⟨(show (visits W X).Nonempty from ⟨p,hp⟩).ne_empty,
            mem_powerset.mpr hs⟩⟩))
      · intro X hX Z hZ he
        exact (hf X hX).injective (hf Z hZ) (by rwa [sdiff_empty,sdiff_empty])
    _ ≤ A.card + 1 := card_insert_le _ _
    _ ≤ _ := by
      rw [add_comm]
      apply Nat.add_le_add_left
      refine le_trans (card_biUnion_le) ?_
      exact sum_le_sum (fun c _ => (card_nonempty_subsets _).le)

end StableMatching.Market
