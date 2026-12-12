import Transition.Bound

/-!
# A capacity bound within one of the maximum

Interior capacity comes from a cut of the unrestricted word. If
one side of the cut is unary, the same word admits a cut at the
corresponding outer edge. This gives the two exterior bounds.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

variable {side : Bool} [DecidableEq α]

theorem outside (h : Cost side x y p q V (run x p++S) n)
    (hu : Weave (run y q) V S) (hp : 0 < p) (hq : 0 < q) (hk : k < n) (hk' : 2 ≤ k) :
    Room side x y p q V k := by
  cases side with
  | false =>
    cases q with
    | zero => omega
    | succ q => exact first_merged h hu hk hk' hp
  | true =>
    obtain ⟨d,hd⟩ := hu.expand
    obtain ⟨i,hi,hi',ha⟩ := hd.dual_slots
    have hh := hd.bounds
    have hb := insert_concat (Insert.zero (run x p)) ha
    simp [Cost] at h
    have ht := exact_cap h (by simpa using hb : Insert i V (run x p++run y q) (run x p++S))
    right; left
    simp [EdgeRoom,fee]
    omega

theorem slide (h : Cost side x y p q (L++R) (S++T) n)
    (hl : Weave (run x p) L S) (hr : Weave (run y q) R T)
    (hL : other x L=0) (hp : 0<p) (hq : 0<q) (hk : k<n) (hk' : 2≤k) :
    Room side x y p q (L++R) k := by
  have he : S=run x p++L := by
    have ht := zero_other hL
    rw [ht] at hl
    simpa [run_add,←ht] using hl.same
  rw [he,List.append_assoc] at h
  exact outside h (hr.swap.prepend L).swap hp hq hk hk'

theorem room_of_cost (h : Cost side x y p q V W n)
    (hp : 0<p) (hq : 0<q) (hk' : 2≤k) (hk : k<n) :
    Room side x y p q V k := by
  cases q with
  | zero => omega
  | succ q =>
    obtain ⟨L,R,S,T,rfl,rfl,hl,hr⟩ := h.weave.marker
      (a:=run x p) (x:=y) (b:=run y q) (by simp [run_succ])
    have he : Weave (run y (q+1)) R (y::T) := by rw [run_succ]; exact hr.left y
    rw [List.append_assoc,List.singleton_append] at h
    by_cases hL : other x L=0
    · exact slide h hl he hL hp hq hk hk'
    by_cases hR : other y R=0
    · have h' := h.flip
      rw [List.reverse_append,List.reverse_append] at h'
      have ht := slide h' (by simpa using he.reverse) (by simpa using hl.reverse)
        (by simpa [other_reverse]) hq hp hk hk'
      simpa using ht.flip
    exact Or.inl (inside h hl he (by omega) (by omega) hk)

theorem room_of_degree (h : Degree side x y p q V n)
    (hp : 0<p) (hq : 0<q) (hk' : 2≤k) (hk : k<n) :
    Room side x y p q V k := by
  obtain ⟨_,he⟩ := cost_of_degree h
  exact room_of_cost he hp hq hk' hk

end Hughes.Gap.Transition
