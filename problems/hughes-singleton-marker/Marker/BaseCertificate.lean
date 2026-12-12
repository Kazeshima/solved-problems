import Marker.Free

/-!
# Certifying the degree for the base-marker orientation
-/

namespace Hughes.Gap
variable {α : Type} {x y z t : α} {a b s w : List α}
  {c i j p q d e f g h k n : Nat} [DecidableEq α]

theorem certify_base (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : FreeSide x z a s p d g) (hb : FreeSide x t b w q e h)
    (hleft : Blocked x y c z a j i k) (hright : Blocked x y c t b i j f)
    (hg : 0 < g ∨ i ≠ c) (hh : 0 < h ∨ j ≠ c) (hmid : 0 < g+h)
    (hins : Insert n (frame x a z c t b) (run x (p+f)++[y]++run x (q+k))
      (patternWord x y s z i j t w)) (hn : n ≤ d+e+3) :
    Attained (frame x a z c t b) (run x (p+f)++[y]++run x (q+k)) (d+e+3) := by
  refine ⟨_,exact_by_masks hins (by omega) hn ?_⟩
  intro m hm₁ hm₂ hm₀
  obtain ⟨l,r,hL,hR,hv,hw,heq⟩ := base_split hm₁ hm₂ hm₀
  obtain ⟨d',hl⟩ := base_expansion hL
  obtain ⟨e',hr⟩ := base_expansion hR
  have hv' : ins r++(ins l).reverse = frame x b t c z a := by
    simpa using congrArg List.reverse hv.symm
  have hw' : showWord r++y::(showWord l).reverse = patternWord x y w t j i z s := by
    simpa using congrArg List.reverse hw.symm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha.side.pay hz ht hy hv.symm hw.symm hl hright hg
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hb.side.pay ht hz hy hv' hw' hr hleft hh
  have hs : other x (showWord l) + other x (showWord r) = other x s + other x w + 2 := by
    have := congrArg (other x) hw
    simp [patternWord,flank,other_reverse,other,hz,ht,hy] at this
    omega
  have hc : d+e+1 ≤ d'+e' := by omega
  rw [pattern_unfold] at hw hw'
  have h₅ := ha.first.inherited hl hv hw (by omega)
  have k₅ := hb.first.inherited hr hv'.symm hw'.symm (by omega)
  have := h₅.cost hL
  have := k₅.cost hR
  omega

theorem single_base (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : d < other x a) (hb : e < other x b) (hq : e < q)
    (hi : f ≤ i) (hj : k ≤ j) (hc : i+j=c+f+k) (hne : i ≠ c)
    (hleft : Blocked x y c z a j i k) (hright : Blocked x y c t b i j f) :
    Attained (frame x a z c t b) (run x (d+f)++[y]++run x (q+k)) (d+e+3) := by
  obtain ⟨s,hs⟩ := free_side hz ha
  obtain ⟨w,hw⟩ := free_active ht hb hq
  obtain ⟨n₁,h₁,_,h₁'⟩ := (hs.side.closedGap.stretch (i-f) f).dual_slots
  obtain ⟨n₂,h₂,_,h₂'⟩ := (hw.side.closedGap.stretch (j-k) k).dual_slots
  refine certify_base hz ht hy hs hw hleft hright (Or.inr hne) (Or.inl (by decide))
    (by decide) (n:=n₁+n₂) ?_ ?_
  · have he : c = i-f+(j-k) := by omega
    rw [he,frame_split]
    simpa [flank,patternWord,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,
      Nat.add_assoc] using base_join h₁' h₂' y
  · omega

theorem triple_base (hy : y ≠ x) (ha : d < other x a) (hb : e < other x b)
    (hp : d < p) (hq : e < q) (hl : a.getLast? = some x) (hr : b.getLast? = some x) :
    Attained (frame x a y 0 y b) (run x p++[y]++run x q) (d+e+3) := by
  obtain ⟨s,hs⟩ := free_active hy ha hp
  obtain ⟨w,hw⟩ := free_active hy hb hq
  obtain ⟨n₁,h₁,_,h₁'⟩ := hs.side.openGap.dual_slots
  obtain ⟨n₂,h₂,_,h₂'⟩ := (hw.side.closedGap.add_clean hy (by simp [hy])).dual_slots
  refine certify_base (i:=0) (j:=0) (f:=0) (k:=0) hy hy hy hs hw
    (Or.inr (Or.inr (Or.inl ⟨hl,rfl⟩))) (Or.inr (Or.inr (Or.inl ⟨hr,rfl⟩)))
    (Or.inl (by decide)) (Or.inl (by decide)) (by decide) (n:=n₁+n₂) ?_ ?_
  · simpa [frame,patternWord,flank,Nat.add_assoc] using base_join h₁' h₂' y
  · omega

end Hughes.Gap
