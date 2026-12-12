import StarCover.Crossing
import StarCover.Prices

/-! Move the first pair coefficient from 1 to 2/ω while keeping both
other coefficients at 1. Along this path the first row stays high. -/

namespace StarCover
noncomputable section
open Set

abbrev Dials (t : ℝ) := Knob t × Knob t × Knob t

variable {t z : ℝ} {p q r : Port}
variable (A : Row t z p q r) (B : Row t z q r p) (C : Row t z r p q)

def Path (d : ℝ) (v : Dials t) : Prop :=
  A.Allowed d 2 v.1 ∧ B.Allowed 1 (1+d) v.2.1 ∧ C.Allowed 1 (d+1) v.2.2

def gap (d : ℝ) (v : Dials t) : ℝ :=
  A.value d 2 v.1 - B.value 1 (1+d) v.2.1 - C.value 1 (d+1) v.2.2

theorem path_closed : IsClosed {y : ℝ × Dials t | Path A B C y.1 y.2} := by
  exact (A.closed_allowed continuous_fst continuous_const continuous_snd.fst).inter
    ((B.closed_allowed continuous_const (continuous_const.add continuous_fst)
      continuous_snd.snd.fst).inter
    (C.closed_allowed continuous_const (continuous_fst.add continuous_const)
      continuous_snd.snd.snd))

theorem gap_continuous : Continuous (fun y : ℝ × Dials t => gap A B C y.1 y.2) := by
  exact ((A.continuous_value continuous_fst continuous_const continuous_snd.fst).sub
    (B.continuous_value continuous_const (continuous_const.add continuous_fst)
      continuous_snd.snd.fst)).sub
    (C.continuous_value continuous_const (continuous_fst.add continuous_const)
      continuous_snd.snd.snd)

theorem path_exists (d : ℝ) (hd : 0 < d) : ∃ v, Path A B C d v := by
  obtain ⟨x,hx⟩ := A.allowed_exists hd 2
  obtain ⟨y,hy⟩ := B.allowed_exists zero_lt_one (1+d)
  obtain ⟨w,hw⟩ := C.allowed_exists zero_lt_one (d+1)
  exact ⟨(x,y,w),hx,hy,hw⟩

variable {A B C} {d : ℝ} {v : Dials t}

theorem Path.packets (hv : Path A B C d v) (hd : d ∈ Icc 1 A.far) :
    A.Offers d 2 (A.value d 2 v.1) ∧ B.Offers 1 (1+d) (B.value 1 (1+d) v.2.1) ∧
      C.Offers 1 (d+1) (C.value 1 (d+1) v.2.2) := by
  have hp := hd.1
  have hb : d*A.ω ≤ 2 := (le_div_iff₀ A.ω_pos).mp hd.2
  exact ⟨A.offers_of_allowed (zero_lt_one.trans_le hp) le_rfl (fun h => (h.not_le hb).elim) hv.1,
    B.offers_of_allowed zero_lt_one (by linarith) (fun _ => rfl) hv.2.1,
    C.offers_of_allowed zero_lt_one (by linarith) (fun _ => rfl) hv.2.2⟩

theorem balanced {x y w : ℝ} (hd : 1 ≤ d) (a : A.Offers d 2 x)
    (b : B.Offers 1 (1+d) y) (c : C.Offers 1 (d+1) w)
    (h : x = y+w) : Verdict A B C := by
  obtain ⟨n,k,P⟩ := a
  obtain ⟨m,l,Q⟩ := b
  obtain ⟨i,j,R⟩ := c
  rw [show (2:ℝ) = 1+1 by norm_num] at P
  have hx := Q.positive
  have hy := R.positive
  exact conclude P Q R (P.paid Q R le_rfl le_rfl (by linarith) (by linarith) (fun _ => h.le))
    (Q.paid R P le_rfl hd (by linarith) (by norm_num) (fun _ => by linarith))
    (R.paid P Q hd le_rfl (by norm_num) (by linarith) (fun _ => by linarith))

theorem path_balance (hab : 1 ≤ A.far)
    (ha : ∃ u, Path A B C 1 u ∧ 0 ≤ gap A B C 1 u)
    (hb : ∃ v, Path A B C A.far v ∧ gap A B C A.far v ≤ 0) : Verdict A B C := by
  have all : ∀ x ∈ Icc 1 A.far, ∃ u, Path A B C x u :=
    fun d hd => path_exists A B C d (zero_lt_one.trans_le hd.1)
  obtain ⟨d,hd,u,v,hp,hq,hu,hv⟩ := crossing (Path A B C) (gap A B C)
    (path_closed A B C) (gap_continuous A B C) all hab ha hb
  obtain ⟨a,b,c⟩ := hp.packets hd
  obtain ⟨a',b',c'⟩ := hq.packets hd
  obtain ⟨l,⟨hl,hr⟩,he⟩ := mix_zero hu hv
  have hs := hd.1
  apply balanced hs (a.mix a' hl hr (by linarith)) (b.mix b' hl hr (by linarith))
    (c.mix c' hl hr (by linarith))
  unfold mix gap at he
  unfold mix
  linarith only [he]

end
end StarCover
