import SingularTrace.Balance

/-! # Extracting the zero conditions for each label -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι]

namespace Cubic

variable {a b c x y z : Mat ι}

/-- The equalities read off those squares needed at label a. -/
structure Sharp (a b c x y z : Mat ι) : Prop where
  ax : a * x = 0
  xa : x * a = 0
  yx : y * x = 0
  zx : z * x = 0
  tied : b * x = c * x
  wall : test a b c y z * a = 0

variable [DecidableEq ι]

theorem local_cost (ha : Split a b c x) (hb : Split b c a y) (hc : Split c a b z) :
    0 ≤ cost a b c x y z ∧ (cost a b c x y z = 0 → Sharp a b c x y z) := by
  let L := 3 • a + (y + z)
  let M := 6 • (b - c) + (y - z)
  have he : (test a b c y z).IsHermitian := by
    unfold test IsHermitian
    simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
      ha.a_psd.1.eq,hb.a_psd.1.eq,hc.a_psd.1.eq,hb.x_psd.1.eq,hc.x_psd.1.eq]
  have hl : L.IsHermitian := by
    unfold L IsHermitian
    simp only [conjTranspose_add,conjTranspose_smul,star_trivial,
      ha.a_psd.1.eq,hb.x_psd.1.eq,hc.x_psd.1.eq]
  have hm : M.IsHermitian := by
    unfold M IsHermitian
    simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
      hb.a_psd.1.eq,hc.a_psd.1.eq,hb.x_psd.1.eq,hc.x_psd.1.eq]
  have hw := hb.x_psd.1.sub hc.x_psd.1
  have p := T_nonneg ha.a_psd he
  have q := T_nonneg ha.p_psd he
  have r := T_nonneg ha.a_psd ha.x_psd.1
  have s := T_nonneg ha.x_psd hl
  have t := T_nonneg ha.x_psd ha.a_psd.1
  have u := T_nonneg ha.x_psd hm
  have v := T_nonneg ha.x_psd hw
  unfold cost
  dsimp only
  constructor
  · linarith only [p,q,r,s,t,u,v]
  intro hz
  have ax := T_zero ha.x_psd ha.a_psd.1 (by linarith only [p,q,r,s,t,u,v,hz])
  have xa := T_zero ha.a_psd ha.x_psd.1 (by linarith only [p,q,r,s,t,u,v,hz])
  have lx := T_zero ha.x_psd hl (by linarith only [p,q,r,s,t,u,v,hz])
  have mx := T_zero ha.x_psd hm (by linarith only [p,q,r,s,t,u,v,hz])
  have wx := T_zero ha.x_psd hw (by linarith only [p,q,r,s,t,u,v,hz])
  have wa := T_zero ha.a_psd he (by linarith only [p,q,r,s,t,u,v,hz])
  have e := sub_eq_zero.mp (show y*x - z*x = 0 by rw [← sub_mul]; exact wx)
  simp only [L,add_mul,smul_mul_assoc,ax,smul_zero,zero_add,e] at lx
  have zx : z * x = 0 := by
    have hh : (2 : ℂ) • (z * x) = 0 := by rw [two_smul]; exact lx
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨ax,xa,e.trans zx,zx,?_,wa⟩
  simp only [M,add_mul,smul_mul_assoc,wx,add_zero] at mx
  have hh : (6 : ℂ) • ((b-c) * x) = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul, Nat.cast_ofNat] using
      (show ((↑(6 : ℕ) : ℂ)) • ((b-c) * x) = 0 by rw [Nat.cast_smul_eq_nsmul]; exact mx)
  rw [← sub_eq_zero, ← sub_mul]
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

theorem all_sharp (ha : Split a b c x) (hb : Split b c a y) (hc : Split c a b z)
    (ht : tr (lhs a b c) = 5 * tr (prodM a b c)) :
    Sharp a b c x y z ∧ Sharp b c a y z x ∧ Sharp c a b z x y := by
  obtain ⟨hp,ep⟩ := local_cost ha hb hc
  obtain ⟨hq,eq⟩ := local_cost hb hc ha
  obtain ⟨hr,er⟩ := local_cost hc ha hb
  have e := balance ha hb hc
  rw [ht, sub_self, mul_zero] at e
  exact ⟨ep (by linarith), eq (by linarith), er (by linarith)⟩

end Cubic
end
end SingularTrace
