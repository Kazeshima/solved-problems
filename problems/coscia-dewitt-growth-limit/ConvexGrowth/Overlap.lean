import ConvexGrowth.Frame

/-! Framed paths can overlap in two labels, improving the exponent
of each finite lower bound from 1/(m+2) to 1/m. -/
namespace ConvexGrowth
open LocalConvex ConvexPatterns List

variable {p q : List ℕ} {k m n : ℕ}

theorem frame_split (hp : p ∈ framed k (m+2)) :
    p = p.take m ++ [m,m+1] ∧ p.take m ~ range m := by
  obtain ⟨hl,_,_,a,ha⟩ := mem_framed.mp hp
  have he : p = a ++ [m,m+1] := by simpa using ha
  have hh : a ~ range m := by
    apply (perm_append_right_iff [m,m+1]).mp
    rw [← he]
    simpa [range_succ] using hl.1
  have hlen : a.length = m := by simpa using hh.length_eq
  have htake : p.take m = a := by rw [he,← hlen,List.take_left]
  rw [htake]
  exact ⟨he,hh⟩

theorem overlap_splice (hp : p ∈ framed k (m+2)) (hq : q ∈ framed k (n+2)) :
    p.take m ++ shift m q ∈ framed k (m+n+2) := by
  obtain ⟨ha,hb⟩ := frame_split hp
  obtain ⟨hl,_,⟨t,ht⟩,_⟩ := mem_framed.mp hp
  obtain ⟨hr,_,⟨u,hu⟩,_⟩ := mem_framed.mp hq
  have he : shift m q = m::(m+1)::shift m u := by rw [hu,shift_cons,shift_cons,Nat.add_zero]
  have hi : p.take m ++ shift m q = p ++ shift m u := by
    calc
      _ = (p.take m ++ [m,m+1]) ++ shift m u := by simp [he]
      _ = _ := by rw [← ha]
  apply mem_framed.mpr
  refine ⟨⟨?_,?_⟩,by omega,⟨t++shift m u,by rw [hi,ht]; rfl⟩,?_⟩
  · rw [Nat.add_assoc,range_eq_range',← range'_append_1,Nat.zero_add,← range_eq_range']
    exact hb.append (shift_perm m hr.1)
  · have hh := (shift_good m k q).mpr hr.2
    rw [he] at hh ⊢
    exact seam.mpr ⟨by rw [← ha]; exact hl.2,hh⟩
  · refine ⟨p.take m ++ shift m (q.take n),?_⟩
    have hh := (frame_split hq).1
    calc
      _ = p.take m ++ shift m (q.take n ++ [n,n+1]) := by rw [← hh]
      _ = _ := by simp [shift,Nat.add_assoc]; omega

theorem overlap_mul (k m n : ℕ) :
    frameCount k (m+2) * frameCount k (n+2) ≤ frameCount k (m+n+2) := by
  unfold frameCount
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t => t.1.take m ++ shift m t.2)
  · rintro ⟨p,q⟩ ht
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ht
    exact overlap_splice hp hq
  · rintro ⟨p,q⟩ ht ⟨u,v⟩ ht' he
    obtain ⟨hp,hp'⟩ := frame_split (Finset.mem_product.mp ht).1
    obtain ⟨hu,hu'⟩ := frame_split (Finset.mem_product.mp ht').1
    have hl := hp'.length_eq.trans hu'.length_eq.symm
    have h₀ : p.take m = u.take m := append_inj_left he hl
    have h₁ : p = u := hp.trans ((congrArg (fun t => t++[m,m+1]) h₀).trans hu.symm)
    exact Prod.ext h₁ (shift_inj (append_inj_right he hl))

end ConvexGrowth
