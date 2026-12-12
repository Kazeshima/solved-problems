import StateMaximum.PrefixCount
import StateMaximum.Protection

/-!
Two reductions for the finite upper certificates.

* Relabel a row, preserving earlier offers and the rejection comparisons
  actually used in the counted histories. Each history has an image of
  the same size, with a different event set for every different history.
* Promote the last allowed offers at each receiver. Every capped trial
  count and every inactive-set volume can only increase.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I J : Market n) (φ : Event n → Event n)
  {X Y : History n} {B : Agent n → ℕ} {e f : Event n}

/-- Local hypothesis for a rowwise relabelling. The comparison is
needed only when an event can use another as a rejection witness. -/
def Preserves (X : History n) : Prop :=
  ∀ e ∈ X, ∀ f, I.Earlier f e → ∀ g ∈ X, I.Beats g f → J.Beats (φ g) (φ f)

structure Transfer : Prop where
  inj : Function.Injective φ
  lift : ∀ e a, J.Earlier a (φ e) → ∃ f, I.Earlier f e ∧ φ f = a

variable {I J φ}

theorem Transfer.reach (ht : I.Transfer J φ) (hx : I.Reach X) (hp : I.Preserves J φ X) :
    J.Reach (X.image φ) := by
  induction hx with
  | start => rw [image_empty]; exact .start
  | @step X e _ hn hr ih =>
    rw [image_insert]
    have sub : X ⊆ insert e X := subset_insert _ _
    apply Reach.step (ih (fun f hf a ha g hg => hp f (sub hf) a ha g (sub hg)))
    · intro he
      obtain ⟨f,hf,hfe⟩ := mem_image.mp he
      exact hn (ht.inj hfe ▸ hf)
    · intro a ha
      obtain ⟨f,hf,rfl⟩ := ht.lift e a ha
      obtain ⟨hfx,g,hg,hgf⟩ := hr f hf
      exact ⟨mem_image_of_mem _ hfx,φ g,mem_image_of_mem _ hg,
        hp e (mem_insert_self _ _) f hf g (sub hg) hgf⟩

theorem Transfer.card (ht : I.Transfer J φ) {F G : Finset (History n)}
    (cover : ∀ X ∈ F, I.Reach X ∧ I.Preserves J φ X ∧
      (J.Reach (X.image φ) → X.image φ ∈ G)) : F.card ≤ G.card := by
  apply card_le_card_of_injOn (fun X => X.image φ)
  · intro X hx
    obtain ⟨hr,hp,hm⟩ := cover X hx
    exact hm (ht.reach hr hp)
  · intro X _ Y _ he
    change X.image φ = Y.image φ at he
    ext e
    have hm : ∀ S : History n, φ e ∈ S.image φ ↔ e ∈ S := by
      intro S
      refine ⟨?_,fun h => mem_image_of_mem _ h⟩
      intro h
      obtain ⟨f,hf,hfe⟩ := mem_image.mp h
      exact ht.inj hfe ▸ hf
    rw [← hm X,← hm Y,he]

/-- At each receiver, a comparison may change only if its earlier
loser is a final allowed offer (or an offer beyond the cap). -/
structure Promotion (I J : Market n) (B : Agent n → ℕ) : Prop where
  same : J.ask = I.ask
  retain : ∀ {g f}, I.Beats g f → I.position f < B f.1 → J.Beats g f

theorem PrefixRun.promote (hx : I.PrefixRun B X) (hp : I.Promotion J B) : J.PrefixRun B X := by
  have ht : I.Transfer J id := by
    refine ⟨Function.injective_id,?_⟩
    intro e a ha
    refine ⟨a,?_,rfl⟩
    simpa [Earlier,hp.same] using ha
  have hpr : I.Preserves J id X := by
    intro e he f hf g _ hgf
    obtain ⟨Y,hy,_,hn,hr⟩ := hx.1.before he
    have hlt := hy.missing_lt hx.1 hn he
    have hpos := hy.position_le (hr f hf).1
    rw [hf.1] at hpos
    apply hp.retain hgf
    rw [hf.1]
    exact lt_of_le_of_lt hpos (lt_of_lt_of_le hlt (hx.2 e.1))
  exact ⟨by simpa using ht.reach hx.1 hpr,hx.2⟩

theorem Promotion.trials (hp : I.Promotion J B) (S : Finset (Agent n)) (p : Agent n) :
    I.cappedTrials B S p ≤ J.cappedTrials B S p := by
  have hi := I.capped_stop B S
  have hx : I.PrefixRun B (I.cappedRun B S) := ⟨hi.reach,I.capped_le B S⟩
  have hs := (J.capped_stop B S).contains (hx.promote hp).1 hi.bound
  exact pointers_mono hs p

theorem Promotion.volume (hp : I.Promotion J B) (K : Finset (Agent n)) :
    ((I.prefixes B).filter (fun X => I.inactive B X = K)).card ≤
      ((J.prefixes B).filter (fun X => J.inactive B X = K)).card := by
  rw [I.inactive_formula,J.inactive_formula]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => hp.trials _ p

end StableMatching.Market
