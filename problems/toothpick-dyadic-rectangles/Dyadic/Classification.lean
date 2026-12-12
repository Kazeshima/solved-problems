import Dyadic.Distinct
import Dyadic.Persist

/-! The exact face set at each dyadic time and the all-time rectangle theorem. -/

namespace Sieve

variable {k n x y : ℤ} {a : Box}

theorem V_bound (h : V (2*k) x y) : 1-k ≤ x ∧ x ≤ k-1 := by
  unfold V at h
  split at h <;> have := bounds h <;> omega

theorem H_bound (h : H (2*k) x y) : -k ≤ y ∧ y ≤ k := by
  unfold H at h
  split at h <;> have := bounds h <;> omega

theorem Face.fits (h : Face (2*k) a) : a.Fits (whole k) := by
  have hp := h.proper
  unfold Box.Proper at hp
  have hl := V_bound ((h.v (x := a.l) (y := a.b) (by omega) (by omega)
    (by omega) (by omega)).mpr (.inl rfl))
  have hr := V_bound ((h.v (x := a.r) (y := a.b) (by omega) (by omega)
    (by omega) (by omega)).mpr (.inr rfl))
  have hb := H_bound ((h.h (x := a.l) (y := a.b) (by omega) (by omega)
    (by omega) (by omega)).mpr (.inl rfl))
  have ht := H_bound ((h.h (x := a.l) (y := a.t) (by omega) (by omega)
    (by omega) (by omega)).mpr (.inr rfl))
  exact ⟨hl.1,hr.2,hb.1,ht.2⟩

/-- All faces at stage 2^(r+1), indexed by a path, an arm and a scale. -/
theorem dyadic_exact (r : ℕ) (a : Box) :
    Face (2*2^r) a ↔
      ∃ (u : List Dir) (d : Dir) (i : ℕ), u.length+i < r ∧ locate true r u d i = a := by
  rw [← tile_exact]
  exact ⟨fun h => ⟨h,h.fits⟩, And.left⟩

theorem Face.at_dyadic (h : Face n a) :
    ∃ r : ℕ, Face (2*2^r) a := by
  let r := n.toNat
  have hb : (r:ℤ) < (2:ℤ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r))
  have hp := h.positive
  have he : (r:ℤ) = n := by unfold r; omega
  exact ⟨r,h.persist (by omega)⟩

theorem Face.allowed (h : Face n a) : a.Allowed := by
  obtain ⟨r,hf⟩ := h.at_dyadic
  obtain ⟨u,d,i,_,rfl⟩ := (dyadic_exact r _).mp hf
  exact locate_allowed true r u d i

/-- OEIS A139250, rectangle conjecture. -/
theorem rectangles (n : ℕ) {a : Box} (h : Face n a) :
    Power a.w ∧ Power a.h ∧ Power (a.w*a.h) ∧ (a.w ≤ 2 ∨ a.h ≤ 2) :=
  ⟨h.allowed.1,h.allowed.2.1,h.allowed.area,h.allowed.2.2⟩

end Sieve
