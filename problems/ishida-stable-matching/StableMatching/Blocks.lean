import StableMatching.Prime

/-!
Static blocks and the implication from behavioural to input primeness.
A paired partition can use the n agent indices as labels because it has
at most n nonempty pairs. Equal-size fibres then identify the two sides.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {X : History n}

/-- All members of the two sets prefer the opposite set to outsiders. -/
def Block (A B : Finset (Agent n)) : Prop :=
  A.Nonempty ∧ A.card = B.card ∧
  (∀ p ∈ A, ∀ r ∈ B, ∀ s ∉ B, I.ask (p,r) < I.ask (p,s)) ∧
  (∀ r ∈ B, ∀ p ∈ A, ∀ q ∉ A, I.keep (q,r) < I.keep (p,r))

def group (P : Agent n → Agent n) (i : Agent n) : Finset (Agent n) :=
  univ.filter (fun p => P p = i)

def Partition (P R : Agent n → Agent n) : Prop :=
  ∀ p, I.Block (group P (P p)) (group R (P p))

def InputPrime : Prop :=
  ∀ P R, I.Partition P R → ∀ p q, P p = P q

def DoublyPrime : Prop := I.InputPrime ∧ I.Prime

variable {I} {P R : Agent n → Agent n}

@[simp] theorem mem_group {i p : Agent n} : p ∈ group P i ↔ P p = i := by
  simp [group]

theorem Reach.preserves (h : I.Reach X) (part : I.Partition P R) :
    ∀ e ∈ X, P e.1 = R e.2 := by
  induction h with
  | start => simp
  | @step X e hx fresh can ih =>
    intro f hf
    rcases mem_insert.mp hf with hfe | hf
    · subst f
      by_contra he
      let A := group P (P e.1)
      let B := group R (P e.1)
      have hep : e.1 ∈ A := mem_group.mpr rfl
      have her : e.2 ∉ B := fun h => he (mem_group.mp h).symm
      obtain ⟨_, size, top, _⟩ := part e.1
      let H := (I.held X).filter (fun a => a.2 ∈ B)
      have hs : B ⊆ H.image Prod.snd := by
        intro r hr
        have hprev : I.Earlier (e.1,r) e :=
          ⟨rfl, top e.1 hep r hr e.2 her⟩
        obtain ⟨a, ha, heq⟩ := I.best_at (can _ hprev).1
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, heq.symm ▸ hr⟩, heq⟩
      have ht : H.image Prod.fst ⊆ A.erase e.1 := by
        intro p hp
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
        obtain ⟨hah, har⟩ := mem_filter.mp ha
        have hne := ((hx.ready_iff fresh).mp can).2 a hah
        exact mem_erase.mpr ⟨hne, mem_group.mpr
          ((ih a (held_subset hah)).trans (mem_group.mp har))⟩
      have hB := le_trans (card_le_card hs) card_image_le
      have hA := card_le_card ht
      have hinj : Set.InjOn Prod.fst (↑H : Set (Event n)) :=
        fun _ ha _ hb hp => hx.held_row (mem_filter.mp ha).1 (mem_filter.mp hb).1 hp
      rw [card_image_of_injOn hinj, card_erase_of_mem hep] at hA
      have hpos : 0 < A.card := card_pos.mpr ⟨_,hep⟩
      change A.card = B.card at size
      omega
    · exact ih f hf

theorem Prime.input (hp : I.Prime) : I.InputPrime := by
  intro P R part p q
  by_contra hne
  obtain ⟨T, ht⟩ := I.terminal_exists
  have hn : (group P (P p)).Nonempty := ⟨p, mem_group.mpr rfl⟩
  have hu : group P (P p) ≠ univ := by
    intro he
    have hq : q ∈ group P (P p) := by rw [he]; exact mem_univ _
    exact hne (mem_group.mp hq).symm
  apply ht.prime_iff.mp hp (group P (P p)) hn hu
  intro a ha b hb he has
  have ga := ht.reach.preserves part a ha
  have gb := ht.reach.preserves part b hb
  exact mem_group.mpr (gb.trans ((congrArg R he.symm).trans (ga.symm.trans (mem_group.mp has))))

theorem doublyPrime_iff : I.DoublyPrime ↔ I.Prime :=
  ⟨And.right, fun hp => ⟨hp.input, hp⟩⟩

end StableMatching.Market
