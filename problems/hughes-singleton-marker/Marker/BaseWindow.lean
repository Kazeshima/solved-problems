import Marker.BaseMaximum

/-!
# Realizing the maximum degree with a base marker

The window construction leaves the first gap of each expansion
untouched, thereby forcing two more starts.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {v : List α} {p q : Nat} [DecidableEq α]

theorem base_full_of_window (hy : y ≠ x) (h : Window x y (p+1) (q+1) v) :
    Attained v (run x p++[y]++run x q) (p+q+2) := by
  obtain ⟨a,b,i,rfl,ha,hb,hp,hq⟩ := h
  obtain ⟨s,hs⟩ := free_first x a (Nat.le_refl p) hp
  obtain ⟨t,ht⟩ := free_first x b (Nat.le_refl q) hq
  obtain ⟨j,hj,_,hj'⟩ := (hs.expansion.repeat_letter hy i).dual_slots
  obtain ⟨k,hk,_,hk'⟩ := ht.expansion.dual_slots
  refine ⟨_,exact_by_masks (base_join hj' hk' y) (by omega) (by omega) ?_⟩
  intro m hm₁ hm₂ hm₀
  obtain ⟨l,r,hL,hR,hv,hw,heq⟩ := base_split hm₁ hm₂ hm₀
  obtain ⟨d,hl⟩ := base_expansion hL
  obtain ⟨e,hr⟩ := base_expansion hR
  have hv' : ins r++(ins l).reverse = b++run y i++a.reverse := by
    simpa using congrArg List.reverse hv.symm
  have hw' : showWord r++y::(showWord l).reverse = t++run y i++y::s.reverse := by
    have he := congrArg List.reverse hw.symm
    have he' : [y]++run y i = run y i++[y] := run_swap y 1 i
    simpa only [List.reverse_append,run_reverse,List.reverse_reverse,List.reverse_cons,
      List.reverse_nil,List.nil_append,he',List.append_assoc,List.singleton_append]
      using he
  have h₁ := hs.expansion.limit hl hv.symm hw.symm hb
  have h₂ := ht.expansion.limit hr hv' hw' ha
  have hh := congrArg (other x) hw
  simp [other_reverse,other] at hh h₁ h₂
  rw [List.append_assoc] at hv hw hv' hw'
  have ha' : other x s ≤ other x (showWord l) := by omega
  have hb' : other x t ≤ other x (showWord r) := by omega
  have hd := hs.expansion.mono hl hv hw ha'
  have he := ht.expansion.mono hr hv'.symm hw'.symm hb'
  have := (hs.inherited hl hv hw ha').cost hL
  have := (ht.inherited hr hv'.symm hw'.symm hb').cost hR
  omega

theorem base_full_iff (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q) :
    Attained v (run x p++[y]++run x q) (p+q+2) ↔ Window x y (p+1) (q+1) v :=
  ⟨fun ⟨_,he⟩ => window_of_base_full hy hp hq he,base_full_of_window hy⟩

theorem base_interior (hy : y ≠ x) (hp : 0 < p) (hq : 0 < q)
    {n k : Nat} (h : Attained v (run x p++[y]++run x q) n)
    (hk : 3 ≤ k) (hkn : k < n) (hv : k < other x v) :
    Attained v (run x p++[y]++run x q) k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨w,hw⟩ := h
  have := base_marker_bound hw
  have hab : Absent true x y p q v (k-1) := by
    change ¬Attained v (run x p++[y]++run x q) (k-1+1)
    rwa [show k-1+1=k by omega]
  have he := hab.boundary hy hp hq (by omega) (by omega) (by simp [offset]; omega)
  rw [show n=p+q+2 by omega] at hw
  have hh := window_witness (rev:=true) hy hp hq (window_of_base_full hy hp hq hw)
  apply hn
  rw [show k=p+q+1 by omega]
  exact hh

end Hughes.Gap
