import FiniteCoupling.Sector

/-! If particle–hole followed by Q exchanges two halves of the bottoms
of the positive doublets, the entire level has dimension divisible by four. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {q P C : Op V}

structure Exchange (q P C : Op V) : Prop where
  swap : ∀ x, C (q x) = star q (C x)
  back : ∀ x, C (star q x) = q (C x)
  nonzero : ∀ x, C x = 0 → x = 0
  proj : ∀ x, P (P x) = P x
  stable : ∀ x, P (ham q x) = ham q (P x)
  bottom : ∀ x, q x = 0 → q (P x) = 0
  changes : ∀ x, P (q (C x)) = q (C x) - q (C (P x))

theorem Exchange.divisible (s : Exchange q P C) (hn : q*q = 0) {e : ℝ} (he : e ≠ 0) :
    4 ∣ finrank ℂ (Level (ham q) e) := by
  let L := Level (ham q) e
  let S := L ⊓ ker q
  have carry (x : V) (hx : x ∈ L) : C x ∈ L := by
    change C x ∈ Level (ham q) e
    rw [mem_level,← map_smul,← mem_level.mp hx,ham]
    simp [s.swap,s.back,add_comm]
  have hi (x : V) (hx : x ∈ S) : P x ∈ S := by
    refine ⟨?_,s.bottom _ hx.2⟩
    change P x ∈ Level (ham q) e
    rw [mem_level,← s.stable,mem_level.mp hx.1,map_smul]
  have ht (x : V) (hx : x ∈ S) : (q*C) x ∈ S :=
    ⟨(preserve hn (carry _ hx.1)).1,nil_apply hn _⟩
  have hj (x : V) (hx : x ∈ S) (hz : (q*C) x = 0) : x = 0 := by
    change q (C x) = 0 at hz
    have hq : q x = 0 := hx.2
    have hl : ham q (C x) = (e:ℂ) • C x := mem_level.mp (carry _ hx.1)
    rw [ham,add_apply,End.mul_apply,End.mul_apply,hz,← s.swap,hq,map_zero,map_zero,
      map_zero,zero_add] at hl
    exact s.nonzero x ((smul_eq_zero.mp hl.symm).resolve_left (by exact_mod_cast he))
  have hs := paired S P (q*C) s.proj hi ht hj s.changes
  rw [doublets hn he,hs,← mul_assoc]
  exact dvd_mul_right _ _

/-- At horizontal length two, m and 1-m are distinct integral charges. -/
theorem transverse_no_fixed (m : ℤ) : 1-m ≠ m := by omega

/-- For even horizontal length, the bottom charges j and X-1-j cannot agree. -/
theorem horizontal_no_fixed (j r : ℤ) : 2*r - 1 - j ≠ j := by omega

/-- X active c modes in excess of the d modes. The sign of particle–hole
squared is -1 when X is 3 modulo 4. -/
theorem square_odd (k d : ℕ) :
    let n := 4*k+3+2*d
    Odd (n*(n-1)/2+d) := by
  dsimp
  have he : (4*k+3+2*d)*(4*k+3+2*d-1)+2*d =
      2*(2*(4*k^2+5*k+1+d*(4*k+3+d))+1) := by
    have h : 4*k+3+2*d-1 = 4*k+2+2*d := by omega
    rw [h]
    ring
  exact ⟨4*k^2+5*k+1+d*(4*k+3+d),by omega⟩

/-- For X=4k+1 and Y=2r+2, an x reflection exchanges the two bottom halves.
The d modes carry an additional minus sign. -/
theorem reflection_odd (k r : ℕ) :
    Odd ((2*k)*(2*r+2)+(2*k)*(2*r+1)+(4*k+1)*(2*r+1)) := by
  exact ⟨8*k*r+5*k+r,by ring⟩

end FiniteCoupling
