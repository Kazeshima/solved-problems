import StarCover.Balancing

/-!
Normalized terminal moments. The first field of a slot is Mᵢ = −⟨Xᵢ⟩,
the second is ⟨Xⱼ Xₖ⟩. The cubic moment is kept separately. We adopt
the real-linear convention of taking real parts after multiplication,
where Xᵢ = i σᵢ.
-/

namespace StarCover
noncomputable section

structure Slot where
  first : ℝ
  across : ℝ

structure View where
  i : Slot
  j : Slot
  k : Slot
  cubic : ℝ

namespace View

def next (F : View) : View := ⟨F.j,F.k,F.i,F.cubic⟩

/-- Multiply by a − u Xⱼ − v Xₖ + w Xⱼ Xₖ. -/
def weight (F : View) (a u v w : ℝ) :=
  a + u*F.j.first + v*F.k.first + w*F.i.across

/-- Insert −Xᵢ as well. -/
def marked (F : View) (a u v w : ℝ) :=
  a*F.i.first + u*F.k.across + v*F.j.across - w*F.cubic

def mag (F : View) (a u v w : ℝ) :=
  F.marked a u v w / F.weight a u v w

structure Ordered (F H : View) (a u v w : ℝ) : Prop where
  base : 0 < F.weight a u v w
  lift : 0 < H.weight a u v w
  le : F.mag a u v w ≤ H.mag a u v w

variable {F H : View} {a u v w : ℝ}

theorem Ordered.diff (o : F.Ordered H a u v w) :
    F.mag a u v w * (H.weight a u v w - F.weight a u v w) ≤
      H.marked a u v w - F.marked a u v w := by
  have hh : F.mag a u v w * H.weight a u v w ≤ H.marked a u v w :=
    (le_div_iff₀ o.lift).mp o.le
  rw [mul_sub, show F.mag a u v w * F.weight a u v w = F.marked a u v w from
    div_mul_cancel₀ _ o.base.ne']
  exact sub_le_sub_right hh _

theorem Ordered.plain (o : F.Ordered H 1 0 0 0) : F.i.first ≤ H.i.first := by
  simpa [mag,weight,marked] using o.le

def slot (F H : View) (h : F.i.first ≤ H.i.first) : Port :=
  ⟨H.i.first-F.i.first,H.i.across-F.i.across,sub_nonneg.mpr h⟩

variable (hi : F.i.first ≤ H.i.first) (hj : F.j.first ≤ H.j.first)
  (hk : F.k.first ≤ H.k.first)

theorem Ordered.symmetric (o : F.Ordered H a u u w) :
    Test (H.cubic-F.cubic) (F.slot H hi) (F.next.slot H.next hj)
      (F.next.next.slot H.next.next hk) u (F.mag a u u w*w) w (F.mag a u u w*u) a := by
  have h := o.diff
  unfold Test
  simp only [slot,next]
  unfold weight marked at h
  linarith only [h]

theorem Ordered.separate {m : ℝ} (o : F.Ordered H 1 u 0 0)
    (o' : F.Ordered H 1 0 u 0) (hu : 0 < u)
    (hm : m ≤ F.mag 1 u 0 0) (hm' : m ≤ F.mag 1 0 u 0) :
    Test (H.cubic-F.cubic) (F.slot H hi) (F.next.slot H.next hj)
      (F.next.next.slot H.next.next hk) 1 0 0 m (2/u) := by
  have h1 := o.diff
  have h2 := o'.diff
  have h3 := mul_le_mul_of_nonneg_right hm (mul_nonneg hu.le (sub_nonneg.mpr hj))
  have h4 := mul_le_mul_of_nonneg_right hm' (mul_nonneg hu.le (sub_nonneg.mpr hk))
  unfold weight marked at h1 h2
  unfold Test
  simp only [slot,next]
  apply le_of_mul_le_mul_left _ hu
  have he : u*(2/u) = 2 := mul_div_cancel₀ _ hu.ne'
  linarith only [h1,h2,h3,h4,congrArg (fun x => x*(H.i.first-F.i.first)) he]

end View
end
end StarCover
