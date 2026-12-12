import MaximizerStructure.Plan

/-!
Applying the insertion theorem along an arbitrary list of fresh,
distinct receiver names.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {a n : ℕ} {I J : Market n} {f g : Event n} {T U : History n}
  {φ : Agent a → Agent n} {D : Finset (History a)}

theorem Represents.execute (L : List (Agent a)) (R : Represents D I f φ)
    (ht : I.Terminal T) (hs : Sole T f) (hi : Function.Injective φ)
    (hn : L.Nodup) (hm : ∀ t ∈ L, (f.1,φ t) ∉ T) :
    ∃ J : Market n, ∃ U, J.Terminal U ∧ Sole U f ∧ T ⊆ U ∧
      (∀ e ∈ U, e ∈ T ∨ ∃ t ∈ L, e = (f.1,φ t)) ∧
      I.states.card + reward D L ≤ J.states.card ∧ Nonempty (Retains I J φ L) := by
  induction L generalizing I T D with
  | nil =>
    exact ⟨I,T,ht,hs,Subset.rfl,fun _ h => .inl h,by simp [reward],⟨Retains.refl I φ⟩⟩
  | cons t L ih =>
    let g : Event n := (f.1,φ t)
    have m : I.Move T f g := ⟨ht,hs.held I,hm t (by simp),rfl⟩
    obtain ⟨hnt,hn'⟩ := List.nodup_cons.mp hn
    have hu : ∀ r ∈ L, (f.1,φ r) ∉ insert g T := by
      intro r hr he
      rcases mem_insert.mp he with he | he
      · have eq : r = t := hi (congrArg Prod.snd he)
        exact hnt (eq ▸ hr)
      · exact hm r (List.mem_cons_of_mem _ hr) he
    have hstep := R.one_gain (t := t) m hs
    obtain ⟨J,U,hj,hf,hsub,hnew,hcost,⟨hret⟩⟩ :=
      ih (R.retarget (t := t) m hs) (m.terminal (hs.safe ht _)) (hs.remains m.diff) hn' hu
    refine ⟨J,U,hj,hf,(subset_insert _ _).trans hsub,?_,?_,
      ⟨Retains.prepend (t := t) m hs hret⟩⟩
    · intro e he
      rcases hnew e he with he | ⟨r,hr,he⟩
      · rcases mem_insert.mp he with he | he
        · exact .inr ⟨t,by simp,he⟩
        · exact .inl he
      · exact .inr ⟨r,List.mem_cons_of_mem _ hr,he⟩
    · rw [reward,← Nat.add_assoc]
      exact le_trans (Nat.add_le_add_right hstep _) hcost

/-- If every represented history already visits every new receiver,
the same comparison family still works after the operation. -/
def Represents.retain {b : ℕ} {ψ : Agent b → Agent n} {L : List (Agent b)}
    (R : Represents D I f φ) (P : Retains I J ψ L)
    (h : ∀ X ∈ D, ∀ t ∈ L, ψ t ∈ (R.code X).image Prod.snd) :
    Represents D J f φ where
  code X := P.code (R.code X)
  valid X hx := P.valid _ (R.valid X hx)
  inj := by
    intro X hx Y hy he
    exact R.inj hx hy (P.inj (mem_states.mpr (R.valid X hx))
      (mem_states.mpr (R.valid Y hy)) he)
  anchor X hx := P.preserves _ (R.valid X hx) (h X hx) (R.anchor X hx)
  covers X hx t ht :=
    image_subset_image (P.preserves _ (R.valid X hx) (h X hx)) (R.covers X hx t ht)

end StableMatching.Market
