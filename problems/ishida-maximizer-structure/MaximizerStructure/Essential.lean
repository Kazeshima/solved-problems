import MaximizerStructure.Growth

/-!
Necessary conditions for a state maximizer. For each unused offer,
its sender's terminal offer must already be essential for a rejection
before anyone addresses the unused receiver.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e f : Event n} {T X : History n} {t : Agent n}

/-- The obstruction forced by local optimality under single insertions. -/
def Protected (T : History n) : Prop :=
  ∀ f ∈ I.held T, ∀ t, (f.1,t) ∉ T → I.EssentialBefore f t

variable {I}

theorem Terminal.protected_of_optimal (ht : I.Terminal T)
    (best : ∀ J : Market n, J.states.card ≤ I.states.card) : I.Protected T := by
  intro f hf t hm
  by_contra hn
  have move : I.Move T f (f.1,t) := ⟨ht,hf,hm,rfl⟩
  exact (not_lt_of_ge (best _)) (move.growth hn)

/-- In an early history, f alone defeats the earlier offer a of a
proposer now free to make x. Neither f nor a is the proposed move x. -/
theorem EssentialBefore.witness (h : I.EssentialBefore f t) (ht : I.Terminal T)
    (hf : f ∈ I.held T) :
    ∃ X x a, I.Reach X ∧ t ∉ X.image Prod.snd ∧ x ∉ X ∧ I.Ready X x ∧
      f ∈ X ∧ a ∈ X ∧ I.Earlier a x ∧ I.Beats f a ∧ ¬ I.Rejected (X.erase f) a := by
  obtain ⟨X,x,hx,htx,hn,hr,hb⟩ := h
  obtain ⟨a,ha⟩ := not_forall.mp hb
  obtain ⟨hax,hnot⟩ := Classical.not_imp.mp ha
  obtain ⟨ham,b,hb,hba⟩ := hr a hax
  have hne : a ≠ f := by
    intro he
    subst a
    exact (mem_held.mp hf).2 ⟨b,ht.contains hx hb,hba⟩
  have hbad : ¬ I.Rejected (X.erase f) a :=
    fun h => hnot ⟨mem_erase.mpr ⟨hne,ham⟩,h⟩
  have hb' : b = f := by
    by_contra hbf
    exact hbad ⟨b,mem_erase.mpr ⟨hbf,hb⟩,hba⟩
  subst b
  exact ⟨X,x,a,hx,htx,hn,hr,hb,ham,hax,hba,hbad⟩

theorem Protected.contest (h : I.Protected T) (ht : I.Terminal T)
    (hf : f ∈ I.held T) (hm : (f.1,t) ∉ T) :
    ∃ X a, I.Reach X ∧ t ∉ X.image Prod.snd ∧
       f ∈ X ∧ a ∈ X ∧ a ≠ f ∧ a.2 = f.2 := by
  obtain ⟨X,_,a,hx,hn,_,_,hf',ha,_,hfa,_⟩ := (h f hf t hm).witness ht hf
  exact ⟨X,a,hx,hn,hf',ha,fun he => hfa.2.ne (congrArg I.keep he),hfa.1.symm⟩

/-- An offer which is the only one at its destination. -/
def Sole (T : History n) (f : Event n) : Prop :=
  f ∈ T ∧ ∀ a ∈ T, a.2 = f.2 → a = f

theorem Sole.held (hs : Sole T f) (I : Market n) : f ∈ I.held T := by
  refine mem_held.mpr ⟨hs.1,?_⟩
  rintro ⟨a,ha,he,hlt⟩
  exact hlt.ne (congrArg I.keep (hs.2 a ha he).symm)

/-- In a locally protected market a sole bidder has visited every receiver. -/
theorem Protected.full (h : I.Protected T) (ht : I.Terminal T) (hs : Sole T f)
    (t : Agent n) : (f.1,t) ∈ T := by
  by_contra hn
  obtain ⟨X,a,hx,_,_,ha,hne,he⟩ := h.contest ht (hs.held I) hn
  exact hne (hs.2 a (ht.contains hx ha) he)

end StableMatching.Market
