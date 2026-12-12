import StateMaximum.Grid
import Mathlib.Data.Fintype.BigOperators

/-!
Product and sum formulas, both with arbitrary support contained in S
and with support exactly S. A factor equal to zero correctly suppresses
holder classes that cannot be reached with full support.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {X : History n} {H S : Finset (Agent n)}
  {b : ℕ}

def limited (S : Finset (Agent n)) (b : ℕ) : Finset (History n) :=
  I.states.filter (fun X => Within S (fun _ => 0) X ∧ ∀ p ∈ S, b ≤ pointers X p)

theorem mem_limited : X ∈ I.limited S b ↔ I.Reach X ∧ Within S (fun _ => 0) X ∧
    ∀ p ∈ S, b ≤ pointers X p := by
  rw [limited,mem_filter,mem_states]

theorem limited_subset (hx : X ∈ I.limited S b) : I.holders X ⊆ S := by
  intro p hp
  by_contra hn
  exact (not_lt_of_ge ((I.mem_limited.mp hx).2.1 p hn)) (holder_pos hp)

theorem limited_support : I.limited S 1 =
    I.states.filter (fun X => X.image Prod.fst = S) := by
  ext X
  rw [I.mem_limited,mem_filter,mem_states]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hb,hpos⟩
    refine Subset.antisymm ?_ (fun p hp => pointers_pos.mp (hpos p hp))
    intro p hp
    by_contra hn
    exact (not_lt_of_ge (hb p hn)) (pointers_pos.mpr hp)
  · intro heq
    subst S
    exact ⟨fun p hp => not_lt.mp (mt pointers_pos.mp hp),
      fun p hp => pointers_pos.mpr hp⟩

private def width (H S : Finset (Agent n)) (b : ℕ) (p : Agent n) :=
  if p ∈ S \ H then I.trials (insert p H) p - b else 1

private def label (H S : Finset (Agent n)) (b : ℕ) (X : History n)
    (hx : X ∈ (I.limited S b).filter (fun Y => I.holders Y = H)) :
    ∀ p, Fin (I.width H S b p) := by
  intro p
  by_cases hp : p ∈ S \ H
  · refine ⟨pointers X p - b,?_⟩
    obtain ⟨hl,hh⟩ := mem_filter.mp hx
    obtain ⟨hr,_,hpos⟩ := I.mem_limited.mp hl
    have hu := hr.free_lt hh (mem_sdiff.mp hp).2
    have hv := hpos p (mem_sdiff.mp hp).1
    rw [width,if_pos hp]
    omega
  · exact ⟨0,by simp [width,hp]⟩

private theorem label_val {p : Agent n}
    (hx : X ∈ (I.limited S b).filter (fun Y => I.holders Y = H)) :
    (I.label H S b X hx p).val =
      if p ∈ S \ H then pointers X p - b else 0 := by
  unfold label
  split <;> rfl

theorem fiber_formula (hs : H ⊆ S) (hb : b ≤ 1) :
    ((I.limited S b).filter (fun X => I.holders X = H)).card =
      ∏ p ∈ S \ H, (I.trials (insert p H) p - b) := by
  have hw : (∏ p ∈ S \ H, (I.trials (insert p H) p - b)) =
      (univ : Finset (∀ p, Fin (I.width H S b p))).card := by
    rw [card_univ,Fintype.card_pi]
    have hfilter : univ.filter (fun p => p ∈ S \ H) = S \ H := by ext; simp
    simp only [Fintype.card_fin,width,← prod_filter,hfilter]
  rw [hw]
  apply card_bij (I.label H S b) (fun _ _ => mem_univ _)
  · intro X hx Y hy heq
    obtain ⟨hlx,hhx⟩ := mem_filter.mp hx
    obtain ⟨hly,hhy⟩ := mem_filter.mp hy
    obtain ⟨rx,bx,mx⟩ := I.mem_limited.mp hlx
    obtain ⟨ry,by',my⟩ := I.mem_limited.mp hly
    apply rx.grid_inj ry hhx hhy
    intro p hp
    by_cases h : p ∈ S
    · have hxy := congrArg Fin.val (congrFun heq p)
      rw [I.label_val,I.label_val,if_pos (mem_sdiff.mpr ⟨h,hp⟩),
        if_pos (mem_sdiff.mpr ⟨h,hp⟩)] at hxy
      have := mx p h
      have := my p h
      omega
    · exact le_antisymm (le_trans (bx p h) (Nat.zero_le _))
        (le_trans (by' p h) (Nat.zero_le _))
  · intro v _
    let c : Agent n → ℕ := fun p => if p ∈ S then (v p).val + b else 0
    have hc : ∀ p, p ∉ H → c p < I.trials (insert p H) p := by
      intro p hp
      by_cases h : p ∈ S
      · have hv : (v p).val < I.width H S b p := (v p).isLt
        unfold width at hv
        conv at hv => rhs; rw [if_pos (mem_sdiff.mpr ⟨h,hp⟩)]
        simpa [c,h] using Nat.lt_sub_iff_add_lt.mp hv
      · simpa [c,h] using I.trials_pos (mem_insert_self p H)
    obtain ⟨X,hr,hh,hX⟩ := I.grid_exists hc
    have hx : X ∈ (I.limited S b).filter (fun Y => I.holders Y = H) := by
      refine mem_filter.mpr ⟨I.mem_limited.mpr ⟨hr,?_,?_⟩,hh⟩
      · intro p hp
        rw [hX p (fun h => hp (hs h))]
        simp [c,hp]
      · intro p hp
        by_cases h : p ∈ H
        · exact le_trans hb (holder_pos (show p ∈ I.holders X by rwa [hh]))
        · simp [hX p h,c,hp]
    refine ⟨X,hx,?_⟩
    funext p
    apply Fin.ext
    rw [I.label_val]
    by_cases h : p ∈ S \ H
    · obtain ⟨hp,hn⟩ := mem_sdiff.mp h
      simp [hp,hn,hX p hn,c]
    · have hv : (v p).val < I.width H S b p := (v p).isLt
      unfold width at hv
      conv at hv => rhs; rw [if_neg h]
      rw [if_neg h]
      omega

theorem limited_formula (I : Market n) (S : Finset (Agent n)) (hb : b ≤ 1) :
    (I.limited S b).card =
      ∑ H ∈ S.powerset, ∏ p ∈ S \ H, (I.trials (insert p H) p - b) := by
  have h : Set.MapsTo I.holders (↑(I.limited S b)) (↑S.powerset) :=
    fun _ hx => mem_powerset.mpr (I.limited_subset hx)
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun H hH => I.fiber_formula (mem_powerset.mp hH) hb

theorem full_support_formula (I : Market n) (S : Finset (Agent n)) :
    (I.states.filter (fun X => X.image Prod.fst = S)).card =
      ∑ H ∈ S.powerset, ∏ p ∈ S \ H, (I.trials (insert p H) p - 1) := by
  rw [← I.limited_support,I.limited_formula S le_rfl]

@[simp] theorem limited_all (I : Market n) : I.limited univ 0 = I.states := by
  simp [limited,Within]

theorem holders_formula (I : Market n) (H : Finset (Agent n)) :
    (I.states.filter (fun X => I.holders X = H)).card =
      ∏ p ∈ univ \ H, I.trials (insert p H) p := by
  simpa using I.fiber_formula (subset_univ H) (Nat.zero_le 1)

theorem count_formula (I : Market n) :
    I.states.card = ∑ H ∈ univ.powerset, ∏ p ∈ univ \ H, I.trials (insert p H) p := by
  simpa using I.limited_formula univ (Nat.zero_le 1)

end StableMatching.Market
