import StarCover.Edge

/-!
Product representation of the zero-field star. Each multiplier
1+s σⱼ σₖ is an edge factor with tanh K = s.
-/

namespace StarCover
noncomputable section
open Real

def posCorner (p q r : ℝ) := cosh (p+q+r)
def negCorner (p q r : ℝ) := cosh (-p+q+r)

theorem posCorner_next (p q r : ℝ) : posCorner q r p = posCorner p q r := by
  unfold posCorner
  congr 1
  ring

theorem corner_cross (p q r : ℝ) :
    (1-edge p q r)^2 * (posCorner p q r * negCorner p q r) =
    (1+edge p q r)^2 * (negCorner q r p * negCorner r p q) := by
  have ha : product p (q+r) = posCorner p q r * negCorner p q r := by
    unfold product posCorner negCorner
    rw [add_assoc,show p-(q+r) = -(-p+q+r) by ring,cosh_neg]
  have hb : product p (q-r) = negCorner q r p * negCorner r p q := by
    unfold product negCorner
    rw [show p+(q-r) = -r+p+q by ring,show p-(q-r) = -q+r+p by ring,mul_comm]
  rw [← ha,← hb,cross]

theorem flip_cross {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    posCorner p q r * (1-edge q r p) * (1-edge r p q) =
      negCorner p q r * (1+edge q r p) * (1+edge r p q) := by
  have a := corner_cross q r p
  have b := corner_cross r p q
  rw [posCorner_next p] at a
  rw [posCorner_next q,posCorner_next p] at b
  have hm := congrArg₂ (· * ·) a b
  have hy : 0 < negCorner q r p := cosh_pos _
  have hz : 0 < negCorner r p q := cosh_pos _
  have hv : 0 < posCorner p q r := cosh_pos _
  have hw : 0 < negCorner p q r := cosh_pos _
  obtain ⟨hl,hh⟩ := edge_mem (p := q) hr hp
  obtain ⟨gl,gh⟩ := edge_mem (p := r) hp hq
  have hnn := sub_pos.mpr hh
  have gnn := sub_pos.mpr gh
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  apply mul_right_cancel₀ (mul_pos hy hz).ne'
  simp only [mul_pow, pow_two] at hm ⊢
  exact (by ac_rfl : _ = _).trans (hm.trans (by ac_rfl))

def scale (p q r : ℝ) := posCorner p q r /
  ((1+edge p q r)*(1+edge q r p)*(1+edge r p q))

theorem scale_pos {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    0 < scale p q r := by
  have a := (edge_mem (p := p) hq hr).1
  have b := (edge_mem (p := q) hr hp).1
  have c := (edge_mem (p := r) hp hq).1
  exact div_pos (cosh_pos _) (by positivity)

theorem scale_next (p q r : ℝ) : scale q r p = scale p q r := by
  unfold scale
  rw [posCorner_next p]
  congr 1
  ring

theorem scaled_pos {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    posCorner p q r = scale p q r * (1+edge p q r)*(1+edge q r p)*(1+edge r p q) := by
  have a := (edge_mem (p := p) hq hr).1
  have b := (edge_mem (p := q) hr hp).1
  have c := (edge_mem (p := r) hp hq).1
  unfold scale
  field_simp
  ring

theorem scaled_neg {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    negCorner p q r = scale p q r * (1+edge p q r)*(1-edge q r p)*(1-edge r p q) := by
  have a := (edge_mem (p := p) hq hr).1
  have b := (edge_mem (p := q) hr hp).1
  have c := (edge_mem (p := r) hp hq).1
  unfold scale
  field_simp
  linarith only [congrArg (fun x => (1+edge p q r)*x) (flip_cross hp hq hr)]

end
end StarCover
