import SmallCoupling.Fractional

/-! A moving spectral threshold on an interval and the one-crossing criterion. -/

noncomputable section
namespace SmallCoupling

open Set

variable {a b : ℝ} {S : Set ℝ} {f g : ℝ → ℝ}

theorem side (c : IsPreconnected S)
    (u : ContinuousOn f S) (v : ContinuousOn g S)
    (h : ∀ t ∈ S, f t ≠ g t) (ha : a ∈ S) (hb : b ∈ S) (l : f a < g a) :
    f b < g b := by
  by_contra! e
  have q : (0:ℝ) ∈ Icc ((f-g) a) ((f-g) b) :=
    ⟨sub_nonpos.mpr l.le,sub_nonneg.mpr e⟩
  obtain ⟨x,hx,t⟩ := c.intermediate_value ha hb (u.sub v) q
  exact h _ hx (sub_eq_zero.mp t)

theorem constant_below {ι : Type} [Fintype ι] {roots : ι → ℝ → ℝ}
    (c : IsPreconnected S) (u : ∀ i, ContinuousOn (roots i) S) (v : ContinuousOn g S)
    (h : ∀ i t, t ∈ S → roots i t ≠ g t) (ha : a ∈ S) (hb : b ∈ S) :
    (Finset.univ.filter fun i => roots i a < g a) =
      (Finset.univ.filter fun i => roots i b < g b) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨side c (u i) v (h i) ha hb,side c (u i) v (h i) hb ha⟩

/-- Two continuous simple levels below the common threshold. A scalar
obstruction (in the application, the resultant) has at most one zero. -/
theorem crossing {w : ℝ → ℝ} (t : a ≤ b)
    (u : ContinuousOn f (Icc a b)) (v : ContinuousOn g (Icc a b))
    (l : f a < g a) (r : g b < f b)
    (obstruction : ∀ x ∈ Ioo a b, f x = g x → w x = 0)
    (isolated : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, w x = 0 → w y = 0 → x = y) :
    ∃ z ∈ Ioo a b, f z = g z ∧ w z = 0 ∧
      (∀ x ∈ Ico a z, f x < g x) ∧ (∀ x ∈ Ioc z b, g x < f x) := by
  have left : (f-g) a < 0 := sub_neg.mpr l
  have right : 0 < (f-g) b := sub_pos.mpr r
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc t (u.sub v) ⟨left.le,right.le⟩
  have az : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact left.ne eq)
  have zb : z < b := lt_of_le_of_ne hz.2 (by rintro rfl; exact right.ne' eq)
  have mid : z ∈ Ioo a b := ⟨az,zb⟩
  have wd := obstruction z mid (sub_eq_zero.mp eq)
  have uq (x : ℝ) (hx : x ∈ Icc a b) (e : f x = g x) : x = z := by
    have d : x ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact l.ne e),
       lt_of_le_of_ne hx.2 (by rintro rfl; exact r.ne' e)⟩
    exact isolated x d z mid (obstruction x d e) wd
  refine ⟨z,mid,sub_eq_zero.mp eq,wd,?_,?_⟩
  · have s : Ico a z ⊆ Icc a b := fun _ h => ⟨h.1,h.2.le.trans zb.le⟩
    exact fun _ hx => side isPreconnected_Ico (u.mono s) (v.mono s)
      (fun x h e => h.2.ne (uq x (s h) e)) (left_mem_Ico.mpr az) hx l
  have s : Ioc z b ⊆ Icc a b := fun _ h => ⟨az.le.trans h.1.le,h.2⟩
  exact fun _ hx => side isPreconnected_Ioc (v.mono s) (u.mono s)
    (fun x h e => h.1.ne' (uq x (s h) e.symm)) (right_mem_Ioc.mpr zb) hx r

end SmallCoupling
