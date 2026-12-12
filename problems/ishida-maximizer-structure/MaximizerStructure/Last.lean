import MaximizerStructure.Vacancy
import MaximizerStructure.Consequences

/-!
The sole terminal offers are precisely the possible last moves.
A unique last move is equivalent to a common vacancy under all
single deletions.
-/

open Finset StableMatching
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {T X : History n} {e f : Event n} {t : Agent n}

theorem Terminal.last_iff (ht : I.Terminal T) :
    Sole T f ↔ f ∈ T ∧ I.Reach (T.erase f) := by
  refine ⟨fun h => ⟨h.1,h.erase_reach ht ht.reach⟩,?_⟩
  rintro ⟨hf,hr⟩
  refine ⟨hf,fun b hb hbf => ?_⟩
  refine by_contra fun hn => ?_
  have hfull : I.Terminal (T.erase f) := by
    apply hr.terminal_of_covered
    intro s
    obtain ⟨a,ha,has⟩ := mem_image.mp (ht.covered s)
    by_cases h : a = f
    · exact ⟨b,mem_erase.mpr ⟨hn,hb⟩,hbf.trans ((congrArg Prod.snd h).symm.trans has)⟩
    · exact ⟨a,mem_erase.mpr ⟨h,ha⟩,has⟩
  exact (mem_erase.mp (hfull.contains ht.reach hf)).1 rfl

theorem Terminal.vacant_iff (ht : I.Terminal T) (he : e ∈ T) :
    I.Vacant e.1 t ↔ ∀ X, I.Reach X → t ∈ X.image Prod.snd → e ∈ X := by
  refine ⟨fun h _ hx hm => h.forces ht he hx hm,?_⟩
  intro h hm
  exact I.not_in_deletion e (h _ (I.run_stopped _).reach hm)

theorem Terminal.unanimous_iff (ht : I.Terminal T) :
    (∀ p, I.Vacant p t) ↔
      ∀ X, I.Reach X → (t ∈ X.image Prod.snd ↔ X = T) := by
  refine ⟨fun h X hx => ⟨?_,fun he => he.symm ▸ ht.covered _⟩,?_⟩
  · intro hm
    exact Subset.antisymm (ht.contains hx) (fun e he => (h e.1).forces ht he hx hm)
  · intro h p
    obtain ⟨e,he,hep⟩ := ht.row p
    rw [← hep,ht.vacant_iff (held_subset he)]
    exact fun X hx hm => ((h X hx).mp hm).symm ▸ held_subset he

theorem Terminal.unique_sole_iff (ht : I.Terminal T) (hs : Sole T f) :
    (∀ e, Sole T e → e = f) ↔ ∀ p, I.Vacant p f.2 := by
  constructor
  · intro h p
    obtain ⟨t,hv,_⟩ := I.vacancy p
    obtain ⟨a,ha,hat⟩ := hv.sole ht
    rw [← h a ha,hat]
    exact hv
  · intro h e he
    exact hs.2 _ he.1 ((he.vacant ht).unique (h e.1))

end StableMatching.Market

namespace StateMaximum
variable {n : ℕ} {I : Market n} {T : History n}

theorem maximizing_vacancy (hn : 0 < n) (h : I.states.card = maximum n)
    (ht : I.Terminal T) :
    ∃! t, ∀ p, I.Vacant p t := by
  obtain ⟨f,hf⟩ := ht.sole_exists hn
  have hh := (optimal_protected h ht).vacancy ht hf
  exact ⟨f.2,fun p => (hh p _).mpr rfl,fun _ hv => (hh f.1 _).mp (hv f.1)⟩

end StateMaximum
