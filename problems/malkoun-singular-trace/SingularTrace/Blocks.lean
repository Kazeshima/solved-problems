import SingularTrace.Common
import SingularTrace.Polar

/-! # Necessity of the four-block decomposition at equality -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- On one orthogonal summand all three inputs agree. On each of the
other three, one vanishes and the remaining two agree. Use double inputs
in the equations to avoid division by two. -/
def SchurBlocks (A B C : Mat ι) : Prop :=
  ∃ D X Y Z : Mat ι, D.PosSemidef ∧ X.PosSemidef ∧ Y.PosSemidef ∧ Z.PosSemidef ∧
    D * X = 0 ∧ D * Y = 0 ∧ D * Z = 0 ∧ X * Y = 0 ∧ X * Z = 0 ∧ Y * Z = 0 ∧
    A + A = D + Y + Z ∧ B + B = D + Z + X ∧ C + C = D + X + Y

namespace Cubic

variable {a b c x y z : Mat ι}

private theorem restricted_pos {A R : Mat ι} (h : A.PosSemidef) (r : R.IsHermitian)
    (e : R * A = R * R) : R.PosSemidef := by
  obtain ⟨P,Q,hp,_,hr,hq⟩ := fill r
  have hv : (R+P) * Q = 1 := Matrix.mul_eq_one_comm.mp hq
  have hpr : P * R = 0 := by
    simpa only [conjTranspose_mul,hp.eq,r.eq,conjTranspose_zero] using congrArg conjTranspose hr
  have f : (R*Q)ᴴ * A * (R*Q) = R := by
    calc
      _ = Qᴴ * (R*A*R) * Q := by rw [conjTranspose_mul,r.eq]; simp only [mul_assoc]
      _ = Qᴴ * ((R+P)ᴴ * R * (R+P)) * Q := by
        rw [conjTranspose_add,r.eq,hp.eq,add_mul,hpr,add_zero,e,mul_add,mul_assoc R R P,hr,
          mul_zero,add_zero]
      _ = ((R+P)*Q)ᴴ * R * ((R+P)*Q) := by rw [conjTranspose_mul]; simp only [mul_assoc]
      _ = R := by rw [hv,conjTranspose_one,one_mul,mul_one]
  rw [← f]
  exact h.conjTranspose_mul_mul_same _

private theorem get_split (a0 : a.PosSemidef) (b0 : b.PosSemidef) (c0 : c.PosSemidef) :
    ∃ x, Split a b c x := by
  have ht : (4 • a - b - c).IsHermitian := by
    show (4 • a - b - c)ᴴ = _
    simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,a0.1.eq,b0.1.eq,c0.1.eq]
  obtain ⟨P,N,hp,hn,ho,he⟩ := TraceSchur.split ht
  have h : pos a b c N = P := by rw [pos,he,sub_add_cancel]
  exact ⟨N,a0,hn,h.symm ▸ hp, by rw [h];exact ho⟩

theorem decompose (a0 : a.PosSemidef) (b0 : b.PosSemidef) (c0 : c.PosSemidef)
    (ht : tr (lhs a b c) = 5 * tr (prodM a b c)) : SchurBlocks a b c := by
  obtain ⟨x,ha⟩ := get_split a0 b0 c0
  obtain ⟨y,hb⟩ := get_split b0 c0 a0
  obtain ⟨z,hc⟩ := get_split c0 a0 b0
  obtain ⟨p,q,r⟩ := all_sharp ha hb hc ht
  obtain ⟨hab,hac⟩ := agree ha hb hc p q r
  let D := topM a x - (x+y+z)
  have ex : D * x = 0 := by
    simp only [D,topM,sub_mul,add_mul,p.ax,p.yx,p.zx,zero_add,add_zero,sub_self]
  have ey : D * y = 0 := by
    unfold D
    rw [hab]
    simp only [topM,sub_mul,add_mul,q.ax,q.yx,q.zx,zero_add,add_zero,sub_self]
  have ez : D * z = 0 := by
    unfold D
    rw [hac]
    simp only [topM,sub_mul,add_mul,r.ax,r.yx,r.zx,zero_add,add_zero,sub_self]
  have hr : D.IsHermitian :=
    ((a0.1.add a0.1).add ha.x_psd.1).sub ((ha.x_psd.1.add hb.x_psd.1).add hc.x_psd.1)
  have ea : a+a = D+y+z := by unfold D topM; abel
  have e : D * (a+a) = D * D := by rw [ea, mul_add, mul_add, ey, ez, add_zero, add_zero]
  refine ⟨D,x,y,z,restricted_pos (a0.add a0) hr e,ha.x_psd,hb.x_psd,hc.x_psd,
    ex,ey,ez,q.zx,r.yx,r.zx,ea,?_,?_⟩
  · unfold D
    rw [hab]
    unfold topM
    abel
  · unfold D
    rw [hac]
    unfold topM
    abel

end Cubic

end
end SingularTrace
