import Marker.Certificate

/-!
# Two witness constructions

The first leaves the last left gap unchanged and enlarges the last
right gap. The second enlarges both and uses a central run yyy.
-/

namespace Hughes.Gap
variable {α : Type} {x y z t : α} {a b : List α}
  {c i j p q d e f k : Nat} [DecidableEq α]

theorem single_side (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (ha : d ≤ other x a) (hb : e ≤ other x b) (hq : e < q)
    (hi : f ≤ i) (hj : k ≤ j) (hc : i+j=c+f+k) (hne : i ≠ c)
    (hleft : Blocked x y c z a j i k) (hright : Blocked x y c t b i j f) :
    Attained (run x (d+f)++[y]++run x (q+k)) (frame x a z c t b) (d+e+2) := by
  obtain ⟨s,hs⟩ := make_side hz ha
  obtain ⟨w,hw⟩ := make_active ht hb hq
  apply certify hz ht hy hs hw hleft hright (Or.inr hne) (Or.inl (by decide)) (by decide)
  have he : c = i-f+(j-k) := by omega
  have hh := (hs.closedGap.stretch (i-f) f).join (hw.closedGap.stretch (j-k) k) y
  rw [he,frame_split]
  simpa [flank,patternWord,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,
    Nat.add_assoc] using hh

theorem triple (hy : y ≠ x) (ha : d ≤ other x a) (hb : e ≤ other x b)
    (hp : d < p) (hq : e < q) (hl : a.getLast? = some x) (hr : b.getLast? = some x) :
    Attained (run x p++[y]++run x q) (frame x a y 0 y b) (d+e+2) := by
  obtain ⟨s,hs⟩ := make_active hy ha hp
  obtain ⟨w,hw⟩ := make_active hy hb hq
  apply certify (i:=0) (j:=0) (f:=0) (k:=0) hy hy hy hs hw
    (Or.inr (Or.inr (Or.inl ⟨hl,rfl⟩))) (Or.inr (Or.inr (Or.inl ⟨hr,rfl⟩)))
    (Or.inl (by decide)) (Or.inl (by decide)) (by decide)
  have he := hw.closedGap.add_clean hy (by simp [hy])
  have hh := hs.openGap.join he y
  simpa [frame,patternWord,flank,Nat.add_assoc] using hh

end Hughes.Gap
