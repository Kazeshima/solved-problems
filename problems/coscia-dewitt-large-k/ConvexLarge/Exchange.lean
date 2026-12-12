import ConvexLarge.Slots
import Mathlib.Logic.Equiv.Basic

/-! Exchange the two ends of an incidence. A loop stays in its own
slot. Every non-loop has a unique opposite incidence. -/
namespace ConvexLarge

variable {L D : ℕ}

def height (v : Place L D) := v.1.val
def dest (v : Place L D) := neighbor v.1 v.2
def prior (v : Place L D) := neighbor v.1 v.2.rev

def Paired (v w : Place L D) :=
  height w = dest v ∧ dest w = height v ∧ (height v = dest v → v=w)

variable {v w z : Place L D}

theorem Paired.symm (h : Paired v w) : Paired w v :=
  ⟨h.2.1.symm,h.1.symm,fun he => (h.2.2 (h.2.1.symm.trans (he.symm.trans h.1))).symm⟩

theorem Paired.unique (hw : Paired v w) (hz : Paired v z) : w=z := by
  by_cases he : height v=dest v
  · exact (hw.2.2 he).symm.trans (hz.2.2 he)
  have hc : w.1=z.1 := Fin.ext (hw.1.trans hz.1.symm)
  apply Prod.ext hc
  apply Fin.ext
  have hn := slot_bounds L D w.1.val
  have hh : neighbor w.1 w.2 = neighbor z.1 z.2 := hw.2.1.trans hz.2.1.symm
  have ht : w.1.val ≠ neighbor w.1 w.2 :=
    fun h => he (hw.2.1.symm.trans (h.symm.trans hw.1))
  rw [← hc] at hh
  unfold neighbor at hh ht
  omega

theorem upward {y : Fin L} {x : ℕ} (h : y.val < x) (ha : x-y.val ≤ above L D y.val) :
    ∃ i : Slot D, neighbor y i = x := by
  have := slot_bounds L D y.val
  refine ⟨⟨2*D-(above L D y.val-(x-y.val)),by omega⟩,?_⟩
  simp only [neighbor]
  omega

theorem downward {y : Fin L} {x : ℕ} (h : x < y.val) (hb : y.val-x ≤ below D y.val) :
    ∃ i : Slot D, neighbor y i = x := by
  have := slot_bounds L D y.val
  refine ⟨⟨below D y.val-(y.val-x),by omega⟩,?_⟩
  simp only [neighbor]
  omega

theorem partner_exists (hD : 0 < D) (v : Place L D) : ∃ w, Paired v w := by
  let y : Fin L := ⟨dest v,neighbor_lt _ _⟩
  have hn := slot_bounds L D v.1.val
  rcases lt_trichotomy (height v) (dest v) with h|h|h
  · have hh : y.val-height v ≤ above L D (height v) := by
      simp only [y,height,dest,neighbor]
      omega
    obtain ⟨j,hj⟩ := downward (y:=y) h ((adjacency hD h y.isLt).mp hh)
    exact ⟨(y,j),rfl,hj,fun he => False.elim (h.ne he)⟩
  · exact ⟨v,h,h.symm,fun _ => rfl⟩
  have hh : height v-y.val ≤ below D (height v) := by
    simp only [y,height,dest,neighbor]
    omega
  obtain ⟨j,hj⟩ := upward (y:=y) h ((adjacency hD h v.1.isLt).mpr hh)
  exact ⟨(y,j),rfl,hj,fun he => False.elim (h.ne he.symm)⟩

noncomputable def exchange (L : ℕ) (hD : 0 < D) : Equiv.Perm (Place L D) :=
  let f (v : Place L D) := Classical.choose (partner_exists hD v)
  have hh (v : Place L D) : Paired v (f v) := Classical.choose_spec (partner_exists hD v)
  let inv : Function.Involutive f := fun v => (hh (f v)).unique (hh v).symm
  ⟨f,f,inv,inv⟩

noncomputable def send (L : ℕ) (hD : 0 < D) : Equiv.Perm (Place L D) :=
  let r (v : Place L D) := (v.1,v.2.rev)
  let inv : Function.Involutive r := fun v => by simp [r]
  (exchange L hD).trans ⟨r,r,inv,inv⟩

theorem send_height (hD : 0 < D) (v : Place L D) :
    height (send L hD v) = dest v :=
  (Classical.choose_spec (partner_exists hD v)).1

theorem send_prior (hD : 0 < D) (v : Place L D) :
    prior (send L hD v) = height v := by
  change neighbor (exchange L hD v).1 (exchange L hD v).2.rev.rev = height v
  rw [Fin.rev_rev]
  exact (Classical.choose_spec (partner_exists hD v)).2.1

end ConvexLarge
