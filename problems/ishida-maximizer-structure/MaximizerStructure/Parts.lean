import MaximizerStructure.Gluing
import MaximizerStructure.Plan

/-!
Arbitrary histories of the two components combine independently.
This gives the product lower bound before insertions, and embeds
either component with the other one held at its terminal state.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {a b n : ℕ} {A : Market a} {B : Market b} {I : Market n}
  {X X' : History a} {Y Y' : History b} {f : Event a}

namespace Piece

variable (P : Piece A I)

def event (e : Event a) : Event n := (P.map e.1,P.map e.2)

theorem event_inj : Function.Injective P.event :=
  fun _ _ h => Prod.ext (P.inj (congrArg Prod.fst h)) (P.inj (congrArg Prod.snd h))

theorem predecessor {u : Event n} {v : Event a} (h : I.Earlier u (P.event v)) :
    ∃ e, P.event e = u ∧ A.Earlier e v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨h1,h2⟩ := h
  change i = P.map v.1 at h1
  subst i
  obtain ⟨z,hz⟩ := P.within v.1 v.2 j h2
  subst j
  refine ⟨(v.1,z),rfl,rfl,?_⟩
  simpa only [event,P.ask] using h2

theorem preserves {e v : Event a} (h : A.Beats e v) :
    I.Beats (P.event e) (P.event v) := by
  exact ⟨congrArg P.map h.1,by simpa only [event,P.keep] using h.2⟩

theorem reach (h : A.Reach X) : I.Reach (X.image P.event) := by
  induction h with
  | start => rw [image_empty]; exact .start
  | @step X e hx hn hr ih =>
    rw [image_insert]
    apply Move.append_ready ih
    intro u hu
    obtain ⟨v,rfl,hv⟩ := P.predecessor hu
    obtain ⟨h',w,hw,hb⟩ := hr _ hv
    exact ⟨mem_image_of_mem _ h',P.event w,mem_image_of_mem _ hw,P.preserves hb⟩

end Piece

namespace TwoPieces

variable (P : TwoPieces A B I)

def merge (X : History a) (Y : History b) : History n :=
  X.image P.left.event ∪ Y.image P.right.event

theorem reverse : P.flip.merge Y X = P.merge X Y := union_comm _ _

theorem mem_left (e : Event a) :
    P.left.event e ∈ P.merge X Y ↔ e ∈ X := by
  constructor
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨x,hx,he⟩ := mem_image.mp hm
      exact P.left.event_inj he ▸ hx
    · obtain ⟨y,_,he⟩ := mem_image.mp hm
      exact False.elim (P.disjoint e.1 y.1 (congrArg Prod.fst he.symm))
  · exact fun h => mem_union.mpr (.inl (mem_image_of_mem _ h))

theorem mem_right (e : Event b) :
    P.right.event e ∈ P.merge X Y ↔ e ∈ Y := by
  rw [← P.reverse]
  exact P.flip.mem_left _

theorem merge_inj (h : P.merge X Y = P.merge X' Y') : X = X' ∧ Y = Y' := by
  constructor
  · ext e
    rw [← P.mem_left (Y := Y),← P.mem_left (Y := Y'),h]
  · ext e
    rw [← P.mem_right (X := X),← P.mem_right (X := X'),h]

theorem merge_reach (hx : A.Reach X) (hy : B.Reach Y) : I.Reach (P.merge X Y) :=
  (P.left.reach hx).union (P.right.reach hy)

include P in
theorem product : A.states.card * B.states.card ≤ I.states.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun Z => P.merge Z.1 Z.2)
  · intro Z h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_states.mpr (P.merge_reach (mem_states.mp hx) (mem_states.mp hy))
  · intro Z _ W _ h
    exact Prod.ext (P.merge_inj h).1 (P.merge_inj h).2

theorem covers_left {r : Agent a} (h : r ∈ X.image Prod.snd) :
    P.left.map r ∈ (P.merge X Y).image Prod.snd := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem Prod.snd ((P.mem_left _).mpr he)

theorem covers_right {r : Agent b} (h : r ∈ Y.image Prod.snd) :
    P.right.map r ∈ (P.merge X Y).image Prod.snd := by
  rw [← P.reverse]
  exact P.flip.covers_left h

theorem terminal (hx : A.Terminal X) (hy : B.Terminal Y) :
    I.Terminal (P.merge X Y) := by
  apply (P.merge_reach hx.reach hy.reach).terminal_of_covered
  intro t
  apply mem_image.mp
  rcases P.cover t with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · exact P.covers_left (hx.covered _)
  · exact P.covers_right (hy.covered _)

theorem no_cross (p : Agent a) (t : Agent b) :
    (P.left.map p,P.right.map t) ∉ P.merge X Y := by
  intro hm
  rcases mem_union.mp hm with hm | hm
  · obtain ⟨x,_,he⟩ := mem_image.mp hm
    exact P.disjoint x.2 t (congrArg Prod.snd he)
  · obtain ⟨y,_,he⟩ := mem_image.mp hm
    exact P.disjoint p y.1 (congrArg Prod.fst he.symm)

theorem sole (hs : Sole X f) : Sole (P.merge X Y) (P.left.event f) := by
  refine ⟨(P.mem_left _).mpr hs.1,?_⟩
  intro e he heq
  rcases mem_union.mp he with he | he
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact congrArg P.left.event (hs.2 x hx (P.left.inj heq))
  · obtain ⟨y,_,rfl⟩ := mem_image.mp he
    exact False.elim (P.disjoint _ _ heq.symm)

def fixed (hx : A.Terminal X) (hs : Sole X f) :
    Represents B.states I (P.left.event f) P.right.map where
  code := P.merge X
  valid _ h := P.merge_reach hx.reach (mem_states.mp h)
  inj _ _ _ _ h := (P.merge_inj h).2
  anchor _ _ := (P.mem_left _).mpr hs.1
  covers _ _ _ h := P.covers_right h

end TwoPieces
end StableMatching.Market
