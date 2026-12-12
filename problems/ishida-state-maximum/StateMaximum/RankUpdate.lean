import StateMaximum.Designations

/-!
For a serial run on the designated positions, the ordinary loads are
the ranks of held offers. A step at a nonempty receiver keeps the
larger rank there and frees the row of smaller rank, including ties.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n b : ℕ} (I : Market n) {e f : Event n} {p r : Agent n} {X Y : History n}

def load (b : ℕ) (X : History n) (r : Agent n) : ℕ :=
  X.sup fun e => if e.2 = r then I.grade b e else 0

theorem load_mono (b : ℕ) (sub : X ⊆ Y) (r : Agent n) :
    I.load b X r ≤ I.load b Y r := sup_mono sub

theorem load_insert (b : ℕ) (e : Event n) (X : History n) :
    I.load b (insert e X) = Function.update (I.load b X) e.2
        (max (I.grade b e) (I.load b X e.2)) := by
  funext r
  by_cases hr : e.2 = r
  · subst r
    simp [load,sup_insert]
  · rw [Function.update_of_ne (Ne.symm hr)]
    simp [load,sup_insert,hr]

theorem load_empty (b : ℕ) (hr : r ∉ X.image Prod.snd) :
    I.load b X r = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro f hf
  rw [if_neg (show f.2 ≠ r from fun h => hr (mem_image.mpr ⟨f,hf,h⟩))]

theorem load_held (hf : f ∈ (I.race b).held X) :
    I.load b X f.2 = I.grade b f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro g hg
    split
    · rename_i h
      exact I.grade_mono (le_of_not_gt (fun hm => (mem_held.mp hf).2 ⟨g,hg,h,hm⟩))
    · exact Nat.zero_le _
  · have hm := le_sup (f := fun e => if e.2 = f.2 then I.grade b e else 0)
      (held_subset hf)
    simpa [load] using hm

variable {I}

private theorem Reach.loser (hx : I.Reach X) (he : I.Rejected X e)
    (hp : pointers X e.1 = I.position e) : e.1 ∉ I.holders X := by
  intro hh
  obtain ⟨g,hg,hge⟩ := mem_image.mp hh
  have eq := hx.held_position hg
  rw [hge,hp] at eq
  have heq := I.ask_inj hge (le_antisymm ((I.position_order hge).mp eq.ge)
    ((I.position_order hge.symm).mp eq.le))
  exact (mem_held.mp hg).2 (heq.symm ▸ he)

/-- With an incumbent at the sampled receiver, the newly free
proposer's next counter is min(d,y)+1. -/
theorem Reach.collision_load (hx : (I.race b).Reach X)
    (hn : e ∉ X) (hr : (I.race b).Ready X e)
    (hf : f ∈ (I.race b).held X) (hfe : f.2 = e.2)
    (de : b < I.position e) (df : b < I.position f) :
    ∃ q ∈ (insert e X).image Prod.fst, q ∉ (I.race b).holders (insert e X) ∧
        pointers (insert e X) q = min (I.grade b e) (I.load b X e.2) := by
  have hy := hx.step hn hr
  have he : pointers (insert e X) e.1 = (I.race b).position e := by
    refine le_antisymm ?_ (hy.position_le (mem_insert_self _ _))
    rw [pointers_step hn,if_pos rfl]
    exact lt_of_not_ge (mt hx.mem_iff_position.mpr hn)
  have heq : e.1 ≠ f.1 := fun h => hn ((Prod.ext h hfe.symm : e = f).symm ▸ held_subset hf)
  have hm : pointers (insert e X) f.1 = (I.race b).position f := by
    rw [pointers_step hn,if_neg heq,add_zero,hx.held_position hf]
  rw [← hfe,I.load_held hf]
  rcases lt_or_ge ((I.ranked b).keep f) ((I.ranked b).keep e) with ht | h
  · refine ⟨f.1,mem_image_of_mem _ (mem_insert_of_mem (held_subset hf)),
      hy.loser (e := f) ⟨e,mem_insert_self _ _,hfe.symm,ht⟩ hm,?_⟩
    rw [hm,I.race_position df,min_eq_right (I.grade_mono ht.le)]
  · have ht := lt_of_le_of_ne h (fun heq => hn
      (((I.ranked b).keep_inj hfe.symm heq).symm ▸ held_subset hf))
    refine ⟨e.1,mem_image_of_mem _ (mem_insert_self _ _),
      hy.loser (e := e) ⟨f,mem_insert_of_mem (held_subset hf),hfe,ht⟩ he,?_⟩
    rw [he,I.race_position de,min_eq_left (I.grade_mono h)]

end StableMatching.Market
