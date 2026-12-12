import Singleton.Period

/-!
# Contiguous insertion at either outer boundary

If a one-slot cut clips to the left or right endpoint, the first
or last |u| letters of the core are a cyclic rotation of u.
-/

namespace Hughes
variable {α : Type} {L R u v z : List α}

private theorem repeated {D : List α} (hu : 0 < u.length)
    (he : D++z++R = u++D++v++R) (t : Nat) (ht : t < D.length+u.length) :
    (D++z++R)[t]? = stream u t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < u.length
    · rw [he,stream_init h]
      simp only [List.append_assoc]
      rw [List.getElem?_append_left h]
    · have h' : (D++z++R)[t]? = (D++z++R)[t-u.length]? := by
        conv => lhs; rw [he]
        simp only [List.append_assoc]
        rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega)]
      rw [h',ih (t-u.length) (by omega) (by omega)]
      unfold stream
      rw [Nat.mod_eq_sub_mod (show t ≥ u.length by omega)]

private theorem cut_difference {x y : List α} (h : x.length ≤ L.length)
    (hv : L++v++R = x++y) : ∃ D, L = x++D ∧ y = D++v++R := by
  rw [List.append_assoc] at hv
  rcases List.append_eq_append_iff.mp hv with ⟨d,hx,he⟩|⟨d,hx,he⟩
  · have := congrArg List.length hx
    rw [List.length_append] at this
    have ed := List.eq_nil_of_length_eq_zero (by omega : d.length = 0)
    exact ⟨[],by simp [hx,ed],by simpa [ed] using he.symm⟩
  · exact ⟨d,hx,by simpa only [List.append_assoc] using he⟩

private theorem inverse_rotation {D w : List α} (hu : 0 < u.length)
    (hw : w.length = u.length) (he : D++u = w++D) :
    ∃ d, ∀ t < u.length, w[t]? = stream u (d+t) := by
  let d := u.length-D.length%u.length
  have hd : D.length%u.length+d = u.length := Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hu))
  have hs : ∀ t < u.length, u[t]? = stream w (D.length+t) := by
    intro t ht
    rw [← local_get D u [] ht,repeated (v:=[]) (by omega : 0 < w.length) (by simp [he])
      _ (by omega)]
  refine ⟨d,?_⟩
  intro t ht
  unfold stream
  rw [hs _ (Nat.mod_lt _ hu)]
  unfold stream
  rw [hw,Nat.add_mod_mod,← Nat.mod_add_mod D.length u.length,← Nat.add_assoc,hd,
    Nat.add_mod_left,Nat.mod_eq_of_lt ht]

private theorem at_right {x y : List α} (hu : 0 < u.length)
    (hz : z.length = u.length + v.length) (hi : L.length+v.length ≤ x.length)
    (h₁ : L++v++R = x++y) (h₂ : L++z++R = x++u++y) :
    ∃ d, ∀ t < u.length, z[v.length+t]? = stream u (d+t) := by
  obtain ⟨D,hx,hR⟩ := cut_difference (x:=L++v) (L:=x) (v:=y) (R:=[]) (y:=R)
    (by simpa only [List.length_append] using hi) (by simpa only [List.append_nil] using h₁.symm)
  rw [List.append_nil] at hR
  have he : z++D = v++D++u := by
    apply List.append_cancel_left (as:=L)
    apply List.append_cancel_right (bs:=y)
    rw [hx,hR] at h₂
    simpa only [List.append_assoc] using h₂
  obtain ⟨w,hw,hd⟩ := cut_difference (x:=v) (L:=z) (v:=D) (R:=[]) (y:=D++u)
    (by omega) (by simpa only [List.append_nil,List.append_assoc] using he)
  rw [List.append_nil] at hd
  have hlen := congrArg List.length hw
  rw [List.length_append] at hlen
  obtain ⟨d,h⟩ := inverse_rotation hu (by omega : w.length = u.length) hd
  refine ⟨d,?_⟩
  intro t ht
  rw [hw,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,h _ ht]

theorem clip_single (hu : 0 < u.length) (hv : 0 < v.length)
    (hz : z.length = u.length + v.length)
    (h : Insert 1 u (L++v++R) (L++z++R)) :
    ∃ i, Split u v z i i u.length ∧
      (i = 0 → ∃ d, ∀ t < u.length, z[t]? = stream u (d+t)) ∧
      (i = v.length → ∃ d, ∀ t < u.length, z[v.length+t]? = stream u (d+t)) := by
  obtain ⟨x,y,h₁,h₂⟩ := as_one h
  have h' := clip (L:=L) (R:=R) (u:=u) (v:=v) (w:=z) (x:=x) (y:=[]) (z:=y)
    (a:=u) (b:=[]) (by simp) (by simpa using h₁) (by simpa using h₂)
  refine ⟨min v.length (x.length-L.length),h',?_,fun hi => at_right hu hz (by omega) h₁ h₂⟩
  intro hi
  obtain ⟨D,hd,he⟩ := cut_difference (by omega) h₁
  have eq : D++z++R = u++D++v++R := by
    apply List.append_cancel_left (as:=x)
    rw [hd,he] at h₂
    simpa only [List.append_assoc] using h₂
  refine ⟨D.length,?_⟩
  intro t ht
  rw [← local_get D z R (by omega : t < z.length),repeated hu eq _ (by omega)]

end Hughes
