import StateMaximum.Collisions

/-!
The designated segment used for the lower bound. Keep any strict row
lists and use receiver priorities ordered by designated rank, breaking
ties by proposer label. The auxiliary run moves the first b undesignated
offers of each row to its end. Only ranks 1 through h-b are used.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n b : ℕ} (I : Market n) {e f : Event n} {p : Agent n}

theorem position_le_size (e : Event n) : I.position e ≤ n := by
  simpa [position] using card_le_univ
    (univ.filter (fun r : Agent n => I.ask (e.1,r) ≤ I.ask e))

theorem position_order (hp : f.1 = e.1) :
    I.position f ≤ I.position e ↔ I.ask f ≤ I.ask e := by
  constructor
  · intro hm
    exact le_of_not_gt fun h => (not_lt_of_ge hm) (I.position_strict ⟨hp.symm,h⟩)
  · intro hm
    rcases hm.lt_or_eq with h | h
    · exact (I.position_strict ⟨hp,h⟩).le
    · rw [I.ask_inj hp h]

theorem target_of_position {r : ℕ} (he : I.position e = r+1) :
    I.target r e.1 = e.2 := by
  have hr : r < n := by have := I.position_le_size e; omega
  have ht := I.target_position e.1 hr
  have eq := ht.trans he.symm
  have hm := I.position_order (f := (e.1,I.target r e.1)) (e := e) rfl
  have hn := I.position_order (e := (e.1,I.target r e.1)) (f := e) rfl
  exact congrArg Prod.snd (I.ask_inj (e := (e.1,I.target r e.1)) (f := e) rfl (le_antisymm (hm.mp eq.le) (hn.mp eq.ge)))

private theorem small_positions (p : Agent n) (hb : b ≤ n) :
    (univ.filter (fun r : Agent n => I.position (p,r) ≤ b)).card = b := by
  cases b with
  | zero =>
    have h : ∀ r : Agent n, ¬ I.position (p,r) ≤ 0 := fun r => not_le_of_gt (I.position_pos _)
    simp [h]
  | succ a =>
    let e := (p,I.target a p)
    have he : I.position e = a+1 := I.target_position _ hb
    have hs : (univ.filter (fun r : Agent n => I.position (p,r) ≤ a+1)) =
        univ.filter (fun r : Agent n => I.ask (p,r) ≤ I.ask e) := by
      ext r
      rw [mem_filter,mem_filter,← he,I.position_order (e := e) (f := (p,r)) rfl]
    rw [hs]
    exact he

/-- Ranks begin at one after skipping the initial b offers. -/
def grade (b : ℕ) (e : Event n) : ℕ := I.position e - b

private def score (b : ℕ) (e : Event n) := I.grade b e * n + e.1.val

private theorem score_strict (h : I.grade b f < I.grade b e) :
    I.score b f < I.score b e := by
  have hm := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at hm
  unfold score
  omega

/-- This is the actual complete market. Offers later than the common
block never enter the lower certificate, so their priorities are free. -/
def ranked (b : ℕ) : Market n where
  ask := I.ask
  keep := I.score b
  ask_inj := I.ask_inj
  keep_inj := by
    intro e f hr he
    rcases lt_trichotomy (I.grade b e) (I.grade b f) with h | h | h
    · exact False.elim ((I.score_strict h).ne he)
    · unfold score at he
      rw [h] at he
      exact Prod.ext (Fin.ext (Nat.add_left_cancel he)) hr
    · exact False.elim ((I.score_strict h).ne he.symm)

theorem ranked_strict (h : I.grade b f < I.grade b e) :
    (I.ranked b).keep f < (I.ranked b).keep e := I.score_strict h

theorem grade_mono (h : (I.ranked b).keep f ≤ (I.ranked b).keep e) :
    I.grade b f ≤ I.grade b e :=
  le_of_not_gt fun ht => (not_lt_of_ge h) (I.ranked_strict ht)

/-- Auxiliary market for deferred acceptance on the designated
segments. The cap preventing overflow will be imposed externally. -/
def race (b : ℕ) : Market n where
  ask e := if I.position e ≤ b then n + I.position e else I.position e
  keep := (I.ranked b).keep
  ask_inj := by
    intro e f hp he
    have hm := I.position_le_size e
    have hn := I.position_le_size f
    have hu := I.position_pos e
    have hv := I.position_pos f
    have heq : I.position e = I.position f := by split_ifs at he <;> omega
    exact I.ask_inj hp (le_antisymm ((I.position_order hp).mp heq.le)
      ((I.position_order hp.symm).mp heq.ge))
  keep_inj := (I.ranked b).keep_inj

theorem race_position (he : b < I.position e) :
    (I.race b).position e = I.grade b e := by
  let A := univ.filter (fun r : Agent n => I.position (e.1,r) ≤ b)
  let C := univ.filter (fun r : Agent n => I.ask (e.1,r) ≤ I.ask e)
  have hc : A ⊆ C := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← I.position_order (e := e) (f := (e.1,r)) rfl]
    exact ((mem_filter.mp hr).2).trans he.le
  have hd : (univ.filter (fun r : Agent n =>
      (I.race b).ask (e.1,r) ≤ (I.race b).ask e)) = C \ A := by
    ext r
    have hp := I.position_pos (e.1,r)
    have hm := I.position_le_size e
    simp only [mem_sdiff,A,C,mem_filter,mem_univ,true_and,race,if_neg (not_le_of_gt he),
      ← I.position_order (e := e) (f := (e.1,r)) rfl]
    split <;> omega
  have ha : A.card = b := I.small_positions _ (he.le.trans (I.position_le_size e))
  rw [position,hd,card_sdiff hc,ha]
  rfl

variable {I} {X : History n}

/-- When another designated step is available, the next offer of a
free row is exactly the target with rank one above its counter. -/
theorem Reach.next_designated (hx : (I.race b).Reach X)
    (hp : p ∉ (I.race b).holders X) (hb : b + pointers X p < n) :
    let e := (p,I.target (b + pointers X p) p)
    e ∉ X ∧ (I.race b).Ready X e ∧ I.grade b e = pointers X p + 1 := by
  let e := (p,I.target (b + pointers X p) p)
  have h : I.position e = b + pointers X p + 1 := I.target_position p hb
  have hg : I.grade b e = pointers X p + 1 := by unfold grade; omega
  have hm := (I.race_position (e := e) (b := b) (by omega)).trans hg
  have hn : e ∉ X := by
    intro he
    have hu := hx.position_le he
    change (I.race b).position e ≤ pointers X p at hu
    omega
  refine ⟨hn,(hx.ready_iff hn).mpr ⟨?_,?_⟩,hg⟩
  · intro f hf
    apply hx.mem_iff_position.mpr
    rw [hf.1]
    exact Nat.le_of_lt_succ (((I.race b).position_strict hf).trans_eq hm)
  · intro f hf hfp
    exact hp (mem_image.mpr ⟨f,hf,hfp⟩)

end StableMatching.Market
