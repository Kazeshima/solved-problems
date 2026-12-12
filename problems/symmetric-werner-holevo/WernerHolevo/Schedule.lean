import WernerHolevo.Assemble
import WernerHolevo.EndRound

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {I X : Type}

def Route.link (R : Route X) (x y : X) := R.edge x y ∨ R.edge y x

theorem Route.link_comm {R : Route X} {x y : X} (h : R.link x y) : R.link y x :=
  Or.symm h

theorem Route.Tracks.both [Fintype X] {R : Route X} {P} (h : R.Tracks P)
    {x y} (hc : R.link x y) (u v) : P.covers (some (x,u)) (some (y,v)) := by
  rcases hc with h'|h'
  · exact h.along x y h' u v
  exact Packet.covers_symm (h.along y x h' v u)

theorem Route.Tracks.tip [Fintype X] {R : Route X} {P} (h : R.Tracks P)
    (b u) : P.covers none (some (R.hole b,u)) :=
  h.center none (some (b,u)) (by simp)

theorem Route.Tracks.body [Fintype X] {R : Route X} {P} (h : R.Tracks P)
    (b c u v) (hne : (R.hole b,u) ≠ (R.hole c,v)) :
    P.covers (some (R.hole b,u)) (some (R.hole c,v)) := by
  apply h.center (some (b,u)) (some (c,v))
  intro e
  apply hne
  exact congrArg (Prod.map R.hole id) (Option.some.inj e)

variable [Fintype I]

structure Schedule (R : I → Route (Points I)) : Prop where
  full : ∀ i, (R i).Full
  hole : ∀ i b, (R i).hole b = (i,b)
  all : ∀ x y, x.1 ≠ y.1 → ∃ i, (R i).link x y

theorem Schedule.solve {R : I → Route (Points I)} (h : Schedule R) :
    Optimal (Sites (Points I)) := by
  choose P hP using fun i => (R i).tracked (h.full i)
  apply assembleDiag P (by simp [Sites])
  · rintro (_|⟨⟨i,x⟩,u⟩) (_|⟨⟨j,y⟩,v⟩) hne
    · exact (hne rfl).elim
    · exact ⟨j,by simpa only [h.hole] using (hP j).tip y v⟩
    · exact ⟨i,Packet.covers_symm (by simpa only [h.hole] using (hP i).tip x u)⟩
    by_cases hij : i = j
    · subst j
      refine ⟨i, ?_⟩
      rw [← h.hole i x, ← h.hole i y]
      exact (hP i).body x y u v (by simpa only [h.hole,ne_eq,Option.some.injEq] using hne)
    obtain ⟨k,hk⟩ := h.all (i,x) (j,y) hij
    exact ⟨k,(hP k).both hk u v⟩
  simp [Sites,Points]
  ring

def Matched (e : Points I ≃ Points I) (x y : Points I) :=
  ∃ i a b, a ≠ b ∧ e (i,a) = x ∧ e (i,b) = y

structure SchedulePlus (R : I → Route (Option (Points I))) (e : Points I ≃ Points I) :
    Prop where
  full : ∀ i, (R i).Full
  hole : ∀ i b, (R i).hole b = some (i,b)
  pole : ∀ x, ∃ i, (R i).link none (some x)
  all : ∀ x y, x.1 ≠ y.1 → Matched e x y ∨ ∃ i, (R i).link (some x) (some y)

theorem SchedulePlus.solve {R : I → Route (Option (Points I))} {e : Points I ≃ Points I}
    (h : SchedulePlus R e) (hi : 3 ≤ Fintype.card I) : Optimal (EndRound.V I) := by
  choose P hP using fun i => (R i).tracked (h.full i)
  obtain ⟨L,hL⟩ := EndRound.exists_last e hi
  let Q : Option I → Packet (EndRound.V I) := fun j => j.elim L P
  apply assemble Q (by simp [EndRound.V,Sites])
  · rintro (_|⟨(_|⟨i,x⟩),u⟩) (_|⟨(_|⟨j,y⟩),v⟩)
    · exact ⟨none,hL.loop _⟩
    · exact ⟨none,hL.pole none (some v)⟩
    · exact ⟨some j,by simpa only [h.hole] using (hP j).tip y v⟩
    · exact ⟨none,hL.pole (some u) none⟩
    · exact ⟨none,hL.pole (some u) (some v)⟩
    · obtain ⟨k,hk⟩ := h.pole (j,y)
      exact ⟨some k,(hP k).both hk u v⟩
    · exact ⟨some i,Packet.covers_symm (by simpa only [h.hole] using (hP i).tip x u)⟩
    · obtain ⟨k,hk⟩ := h.pole (i,x)
      exact ⟨some k,(hP k).both (Route.link_comm hk) u v⟩
    by_cases hij : i=j
    · subst j
      rw [← h.hole i x, ← h.hole i y]
      by_cases he : ((R i).hole x,u) = ((R i).hole y,v)
      · rw [he]
        exact ⟨none,hL.loop _⟩
      exact ⟨some i,(hP i).body _ _ _ _ he⟩
    rcases h.all (i,x) (j,y) hij with ⟨l,a,b,hab,ha,hb⟩|⟨l,hl⟩
    · rw [← ha,← hb]
      exact ⟨none,hL.pair l a b hab u v⟩
    exact ⟨some l,(hP l).both hl u v⟩
  simp [EndRound.V,Sites,Points]
  ring

end WernerHolevo
