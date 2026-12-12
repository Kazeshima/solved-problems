import MaximizerStructure.SoleMove

/-!
Insert several foreign destinations before one sole bidder's last
offer. A comparison family D of states supplies a lower bound on
the gain. At each step count the states of D visiting the required
initial segment. Keep maps on all old histories for later use.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {a n : ℕ} {I J : Market n} {f g : Event n} {T U : History n}
  {φ : Agent a → Agent n} {D : Finset (History a)}

/-- States from a comparison family visiting t. -/
def visits (D : Finset (History a)) (t : Agent a) :=
  D.filter (fun X => t ∈ X.image Prod.snd)

/-- Sum, over nonempty prefixes, of the numbers of states visiting
all the destinations in the prefix. -/
def reward (D : Finset (History a)) : List (Agent a) → ℕ
  | [] => 0
  | t :: ts => (visits D t).card + reward (visits D t) ts

/-- An injective representation of D by histories containing f. -/
structure Represents (D : Finset (History a)) (I : Market n) (f : Event n)
    (φ : Agent a → Agent n) where
  code : History a → History n
  valid : ∀ X ∈ D, I.Reach (code X)
  inj : Set.InjOn code (↑D)
  anchor : ∀ X ∈ D, f ∈ code X
  covers : ∀ X ∈ D, ∀ t ∈ X.image Prod.snd, φ t ∈ (code X).image Prod.snd

/-- A map on the whole state set, retaining every old event in the
histories which already visit all the required receivers. -/
structure Retains (I J : Market n) (φ : Agent a → Agent n) (L : List (Agent a)) where
  code : History n → History n
  valid : ∀ X, I.Reach X → J.Reach (code X)
  inj : Set.InjOn code (↑I.states)
  preserves : ∀ X, I.Reach X → (∀ t ∈ L, φ t ∈ X.image Prod.snd) → X ⊆ code X

namespace Represents

variable (R : Represents D I f φ)
variable {t : Agent a}

def retarget (m : I.Move T f (f.1,φ t)) (hs : Sole T f) :
    Represents (visits D t) (I.insertOffer f (f.1,φ t)) f φ where
  code X := Move.lift f (f.1,φ t) (R.code X)
  valid X hx := m.lifted (hs.safe m.stop _) (R.valid X (mem_filter.mp hx).1)
  inj := by
    intro X hx Y hy he
    have hu := (mem_filter.mp hx).1
    have hv := (mem_filter.mp hy).1
    exact R.inj hu hv (m.inj (mem_states.mpr (R.valid X hu))
      (mem_states.mpr (R.valid Y hv)) he)
  anchor := by
    intro X hx
    obtain ⟨hu,hv⟩ := mem_filter.mp hx
    have he : (f.1,φ t).2 ∈ (R.code X).image Prod.snd := R.covers X hu t hv
    exact Move.full_lift f he (R.anchor X hu)
  covers := by
    intro X hx r hr
    obtain ⟨hu,hv⟩ := mem_filter.mp hx
    have he : (f.1,φ t).2 ∈ (R.code X).image Prod.snd := R.covers X hu t hv
    exact image_subset_image (Move.full_lift f he) (R.covers X hu r hr)

include R in
theorem one_gain (m : I.Move T f (f.1,φ t)) (hs : Sole T f) :
    I.states.card + (visits D t).card ≤ (I.insertOffer f (f.1,φ t)).states.card := by
  refine le_trans (Nat.add_le_add_left ?_ _) (m.gain hs)
  have hi : Set.InjOn R.code (↑(visits D t) : Set (History a)) :=
    R.inj.mono (filter_subset _ _)
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_states.mpr (R.valid Y hu),R.anchor Y hu,R.covers Y hu t hv⟩

end Represents

namespace Retains

def refl (I : Market n) (φ : Agent a → Agent n) : Retains I I φ [] where
  code := id
  valid _ h := h
  inj _ _ _ _ h := h
  preserves _ _ _ := Subset.rfl

def prepend {t : Agent a} {L : List (Agent a)}
    (m : I.Move T f (f.1,φ t)) (hs : Sole T f)
    (P : Retains (I.insertOffer f (f.1,φ t)) J φ L) : Retains I J φ (t :: L) where
  code X := P.code (Move.lift f (f.1,φ t) X)
  valid X hx := P.valid _ (m.lifted (hs.safe m.stop _) hx)
  inj := by
    intro X hx Y hy he
    have hu := m.lifted (hs.safe m.stop _) (mem_states.mp hx)
    have hv := m.lifted (hs.safe m.stop _) (mem_states.mp hy)
    exact m.inj hx hy (P.inj (mem_states.mpr hu) (mem_states.mpr hv) he)
  preserves := by
    intro X hx hc
    have ht : (f.1,φ t).2 ∈ X.image Prod.snd := hc t (by simp)
    have hu := Move.full_lift f ht
    apply hu.trans
    apply P.preserves _ (m.lifted (hs.safe m.stop _) hx)
    exact fun r hr => image_subset_image hu (hc r (List.mem_cons_of_mem _ hr))

end Retains

end StableMatching.Market
