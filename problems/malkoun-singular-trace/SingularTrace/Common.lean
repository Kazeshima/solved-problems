import SingularTrace.Zeros

/-! # A common upper matrix at equality -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι]

namespace Cubic

/-- The three matrices obtained by adding each negative part to twice
its corresponding input must agree. -/
def topM (a x : Mat ι) := a + a + x

private def harmonic (A B C : Mat ι) := (A + A - B - C) * A = 0

variable {a b c x y z : Mat ι}

private theorem harmonic_at (hs : Split a b c x) (h : Sharp a b c x y z) :
    harmonic (topM a x) (topM b y) (topM c z) := by
  let L := topM a x + topM a x - topM b y - topM c z
  have ha : L * a = 0 := by
    have e : L = test a b c y z + x + x := by unfold L topM test; abel
    rw [e,add_mul,add_mul,h.wall,h.xa,add_zero,add_zero]
  have hx : L * x = 0 := by
    have e : L = pos a b c x + pos a b c x - (a+a+a+a) - y - z := by
      unfold L topM pos
      abel
    rw [e, sub_mul, sub_mul, sub_mul, add_mul, hs.orth, h.yx, h.zx]
    simp only [add_mul,h.ax,add_zero,sub_zero]
  change L * (a + a + x) = 0
  rw [mul_add,mul_add,ha,hx,add_zero,add_zero]

variable [DecidableEq ι]

private theorem consensus {A B C : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    (c : C.IsHermitian) (p : harmonic A B C) (q : harmonic B C A) (r : harmonic C A B) :
    A = B ∧ A = C := by
  have h : (A-B)ᴴ * (A-B) + (B-C)ᴴ * (B-C) + (C-A)ᴴ * (C-A) = 0 := by
    rw [(a.sub b).eq,(b.sub c).eq,(c.sub a).eq]
    calc
      _ = (A+A-B-C)*A + (B+B-C-A)*B + (C+C-A-B)*C := by noncomm_ring
      _ = 0 := by rw [show (A+A-B-C)*A = 0 from p, show (B+B-C-A)*B = 0 from q,
        show (C+C-A-B)*C = 0 from r, add_zero, add_zero]
  have x := congrArg tr h
  simp only [tr_add] at x
  have t : tr (0 : Mat ι) = 0 := by simp [tr]
  rw [t] at x
  have h₁ := tr_square (A-B)
  have h₂ := tr_square (B-C)
  have h₃ := tr_square (C-A)
  refine ⟨sub_eq_zero.mp ?_, (sub_eq_zero.mp ?_).symm⟩
  · rw [← conjTranspose_mul_self_eq_zero]
    exact faithful (posSemidef_conjTranspose_mul_self _) (by linarith)
  · rw [← conjTranspose_mul_self_eq_zero]
    exact faithful (posSemidef_conjTranspose_mul_self _) (by linarith)

theorem agree (ha : Split a b c x) (hb : Split b c a y) (hc : Split c a b z)
    (p : Sharp a b c x y z) (q : Sharp b c a y z x) (r : Sharp c a b z x y) :
    topM a x = topM b y ∧ topM a x = topM c z :=
  consensus ((ha.a_psd.1.add ha.a_psd.1).add ha.x_psd.1)
    ((hb.a_psd.1.add hb.a_psd.1).add hb.x_psd.1)
    ((hc.a_psd.1.add hc.a_psd.1).add hc.x_psd.1)
    (harmonic_at ha p) (harmonic_at hb q) (harmonic_at hc r)

end Cubic
end
end SingularTrace
