import SingularTrace.Blocks

/-! # The block description implies equality of the matrices themselves -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
private theorem reverse_zero {A B : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    (e : A * B = 0) : B * A = 0 := by
  simpa only [conjTranspose_mul,a.eq,b.eq,conjTranspose_zero] using congrArg conjTranspose e

private theorem scale_both (A B C : Mat ι) :
    lhs (A+A) (B+B) (C+C) = (8:ℂ) • lhs A B C ∧
    rhs (A+A) (B+B) (C+C) = (8:ℂ) • rhs A B C := by
  have n (M : Mat ι) : (8:ℂ) • M = (8:ℕ) • M := by
    simpa using Nat.cast_smul_eq_nsmul ℂ (8 : ℕ) M
  have e (k : ℕ) (M : Mat ι) : (k : ℤ) • M = k • M := natCast_zsmul M k
  simp only [lhs, rhs, prodM, cubes, squares, sumM, n,
    show (6 : ℤ) = ↑(6 : ℕ) by rfl, show (5 : ℤ) = ↑(5 : ℕ) by rfl, e]
  constructor <;> noncomm_ring

set_option maxHeartbeats 2400000 in
private theorem blocks_identity {D X Y Z : Mat ι}
    (dx : D*X=0) (dy : D*Y=0) (dz : D*Z=0) (xy : X*Y=0) (xz : X*Z=0) (yz : Y*Z=0)
    (xd : X*D=0) (yd : Y*D=0) (zd : Z*D=0) (yx : Y*X=0) (zx : Z*X=0) (zy : Z*Y=0) :
    lhs (D+Y+Z) (D+Z+X) (D+X+Y) = rhs (D+Y+Z) (D+Z+X) (D+X+Y) := by
  have es : sumM (D+Y+Z) (D+Z+X) (D+X+Y) = 3 • D + 2 • (X+Y+Z) := by
    unfold sumM
    abel
  have e6 (M : Mat ι) : (6 : ℤ) • M = (6 : ℕ) • M := natCast_zsmul M 6
  have e5 (M : Mat ι) : (5 : ℤ) • M = (5 : ℕ) • M := natCast_zsmul M 5
  simp only [lhs,rhs,prodM,squares,cubes,es,e6,e5,pow_succ,pow_zero,one_mul,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_assoc,
    dx,dy,dz,xy,xz,yz,xd,yd,zd,yx,zx,zy,mul_zero,zero_mul,add_zero,zero_add,smul_zero]
  simp only [← mul_assoc, dx,dy,dz,xy,xz,yz,xd,yd,zd,yx,zx,zy,zero_mul,add_zero,zero_add,smul_zero]
  abel

theorem SchurBlocks.identity {A B C : Mat ι} (h : SchurBlocks A B C) :
    lhs A B C = rhs A B C := by
  obtain ⟨D,X,Y,Z,d,x,y,z,dx,dy,dz,xy,xz,yz,a,b,c⟩ := h
  have e := blocks_identity dx dy dz xy xz yz
    (reverse_zero d.1 x.1 dx) (reverse_zero d.1 y.1 dy) (reverse_zero d.1 z.1 dz)
    (reverse_zero x.1 y.1 xy) (reverse_zero x.1 z.1 xz) (reverse_zero y.1 z.1 yz)
  rw [← a, ← b, ← c, (scale_both A B C).1, (scale_both A B C).2] at e
  exact smul_right_injective (Mat ι) (show (8:ℂ) ≠ 0 by norm_num) e

end
end SingularTrace
