import MaximizerStructure.Parts
import MaximizerStructure.Execute
import MaximizerStructure.Targets

/-!
Insert foreign offers on both sides of a direct sum. The second side
can still use the comparison histories with the first operation
completed. Reserve each sole receiver from these lists to allow
one final insertion.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {a b n : ℕ} {A : Market a} {B : Market b} {I : Market n}
  {X : History a} {Y : History b} {f : Event a} {g : Event b}

namespace TwoPieces

variable (P : TwoPieces A B I)
include P in
theorem boost (hx : A.Terminal X) (hy : B.Terminal Y)
    (hf : Sole X f) (hg : Sole Y g) (L : List (Agent a)) (R : List (Agent b))
    (hl : L.Nodup) (hr : R.Nodup)
    (hlf : ∀ t ∈ L, t ≠ f.2) (hrg : ∀ t ∈ R, t ≠ g.2) :
    ∃ K : Market n, A.states.card * B.states.card + reward A.states L +
      reward B.states R + 1 ≤ K.states.card := by
  obtain ⟨J,U,hj,_,hsub,hnew,hcost,⟨k⟩⟩ :=
    (P.fixed hx hf).execute R (P.terminal hx hy) (P.sole hf) P.right.inj hr
      (fun t _ => P.no_cross f.1 t)
  have old : Sole (P.merge X Y) (P.right.event g) := by
    rw [← P.reverse]
    exact P.flip.sole hg
  have hs : Sole U (P.right.event g) := by
    refine ⟨hsub old.1,?_⟩
    intro e he heq
    rcases hnew e he with he | ⟨t,ht,he⟩
    · exact old.2 e he heq
    · subst e
      exact False.elim (hrg t ht (P.right.inj heq))
  have miss : ∀ t : Agent a, (P.right.map g.1,P.left.map t) ∉ U := by
    intro t he
    rcases hnew _ he with he | ⟨r,_,he⟩
    · rw [← P.reverse] at he
      exact P.flip.no_cross g.1 t he
    · exact P.disjoint f.1 g.1 (congrArg Prod.fst he.symm)
  let D := P.flip.fixed hy hg
  have covers : ∀ Z ∈ A.states, ∀ t ∈ R, P.right.map t ∈ (D.code Z).image Prod.snd :=
    fun _ _ _ _ => P.flip.covers_left (hy.covered _)
  obtain ⟨K,V,hk,hs',_,hnew',hcost',_⟩ :=
    (D.retain k covers).execute L hj hs P.left.inj hl (fun t _ => miss t)
  let e := (P.right.map g.1,P.left.map f.2)
  have hn : e ∉ V := by
    intro he
    rcases hnew' _ he with he | ⟨t,ht,he⟩
    · exact miss _ he
    · exact hlf t ht (P.left.inj (congrArg Prod.snd he.symm))
  have m : K.Move V (P.right.event g) e := ⟨hk,hs'.held K,hn,rfl⟩
  refine ⟨K.insertOffer (P.right.event g) e,?_⟩
  have hgain := m.growth (hs'.safe hk _)
  have hi := P.product
  omega

end TwoPieces

theorem Protected.combine (hx : A.Terminal X) (hy : B.Terminal Y)
    (ha : 0 < a) (hb : 0 < b) (hA : A.Protected X) (hB : B.Protected Y) :
    ∃ K : Market (a+b), A.states.card * B.states.card + floorReward a A.states.card +
      floorReward b B.states.card + 1 ≤ K.states.card := by
  obtain ⟨f,hf⟩ := hx.sole_exists ha
  obtain ⟨g,hg⟩ := hy.sole_exists hb
  obtain ⟨L,hl,hlf,hlb⟩ := hA.targets hx hf
  obtain ⟨R,hr,hrg,hrb⟩ := hB.targets hy hg
  obtain ⟨K,hk⟩ := (Gluing.pieces A B).boost hx hy hf hg L R hl hr hlf hrg
  exact ⟨K,by omega⟩

end StableMatching.Market
