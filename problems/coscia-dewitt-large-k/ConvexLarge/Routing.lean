import ConvexLarge.Exchange
import ConvexLarge.Guide
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Prod

/-! Rotating the slots and crossing to the other end connects the
whole graph. Only one extra unit of positive change is needed. -/
namespace ConvexLarge

variable {L D K : ℕ}

def root (hL : 0 < L) (D : ℕ) : Place L D := (⟨0,hL⟩,⟨D,by omega⟩)

theorem root_height (hL : 0 < L) (D : ℕ) : height (root hL D) = 0 := rfl

theorem root_prior (hL : 0 < L) (D : ℕ) : prior (root hL D) = 0 := by
  have := slot_bounds L D 0
  simp only [root,prior,neighbor,Fin.val_rev]
  omega

def turn (L D : ℕ) : Equiv.Perm (Place L D) :=
  Equiv.prodCongr (Equiv.refl _) (finRotate _)

noncomputable def slide (L : ℕ) (hD : 0 < D) : Equiv.Perm (Place L D) :=
  (turn L D).trans (send L hD)

theorem turn_le (i : Slot D) : (finRotate (2*D+1) i).val ≤ i.val+1 := by
  rw [coe_finRotate]
  split <;> omega

theorem column {P : Place L D → Prop} (ht : ∀ v, P (turn L D v) ↔ P v)
    (y : Fin L) (i : Slot D) : P (y,i) ↔ P (y,0) := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < 2*D := by omega
    have hh := ht (y,⟨i,by omega⟩)
    change P (y,finRotate (2*D+1) ⟨i,_⟩) ↔ _ at hh
    rw [finRotate_of_lt h] at hh
    exact hh.trans (ih (by omega))

theorem routes (hL : 0 < L) (hD : 0 < D) :
    Connected (send L hD) (slide L hD) (root hL D) := by
  intro P hp ha hb
  have ht (v) : P (turn L D v) ↔ P v := (ha (turn L D v)).symm.trans (hb v)
  have h (y : Fin L) : P (y,0) := by
    rcases y with ⟨y,hy⟩
    induction y with
    | zero => exact (column ht _ (root hL D).2).mp hp
    | succ y ih =>
      let z : Fin L := ⟨y,by omega⟩
      have ha' : y+1-z.val ≤ above L D z.val := by
        rw [above_spec (by unfold z; simp) hD]
        simpa [z,hy] using hD
      obtain ⟨j,hj⟩ := upward (y:=z) (x:=y+1) (by simp [z]) ha'
      have hs := (ha (z,j)).mpr ((column ht z j).mpr (ih z.isLt))
      have he : (send L hD (z,j)).1 = ⟨y+1,hy⟩ := Fin.ext ((send_height hD (z,j)).trans hj)
      have := (column ht (send L hD (z,j)).1 (send L hD (z,j)).2).mp hs
      rwa [he] at this
  rintro ⟨y,i⟩
  exact (column ht y i).mpr (h y)

def Moves (hD : 0 < D) (K : ℕ) (v w : Place L D) :=
  ∃ j : Slot D, j.val ≤ v.2.val+K ∧ w=send L hD (v.1,j)

theorem Moves.legal {hD : 0 < D} {v w : Place L D} (h : Moves hD K v w) :
    prior w=height v ∧ prior v+height w ≤ 2*height v+(K+1) := by
  obtain ⟨j,hj,rfl⟩ := h
  rw [send_prior,send_height]
  have := opposite v.1 v.2
  have := neighbor_gap hj v.1
  simp only [prior,dest,height,true_and]
  omega

theorem guide_moves {Q : Queues (Place L D)} {hD : 0 < D}
    (h : Pairing (send L hD) (slide L hD) Q) (hK : 0 < K) {v w : Place L D}
    (hw : w ∈ Q v) : Moves hD K v w := by
  rcases h.one_of hw with rfl|rfl
  · exact ⟨v.2,by omega,rfl⟩
  exact ⟨finRotate _ v.2,by have := turn_le v.2; omega,rfl⟩

end ConvexLarge
