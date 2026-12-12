import Transition.Score

/-!
# The interval theorem if either source has at most two constant runs

There is no bound on the other word, on the lengths of the runs
or on the alphabet. Empty words are included.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {U V : List α} {n p q : Nat}

open Transition

theorem Transition.no_gap {side : Bool} (hx : x≠y) (hp : 0<p) (hq : 0<q)
    (h : Degree side x y p q V n) :
    ∀ k, 0<k → k≤n → Degree side x y p q V k := by
  classical
  obtain ⟨m,_,hm⟩ := highest side V hx hp hq
  have := (hm n).mp h
  exact fun k hk he => (hm k).mpr ⟨hk,by omega⟩

theorem inserted_two_run (hu : Ordered x y U) (h : Attained U V n) :
    ∀ k, 0<k → k≤n → Attained U V k := by
  obtain ⟨p,q,rfl⟩ := hu
  by_cases hx : x=y
  · subst y
    rw [←run_add] at h ⊢
    exact one_common_interval
      (fun _ ha _ _ hb _ => (run_mem ha).trans (run_mem hb).symm) h
  by_cases hp : p=0
  · simp only [hp,run_zero,List.nil_append] at h ⊢
    exact one_common_interval
      (fun _ ha _ _ hb _ => (run_mem ha).trans (run_mem hb).symm) h
  by_cases hq : q=0
  · simp only [hq,run_zero,List.append_nil] at h ⊢
    exact one_common_interval
      (fun _ ha _ _ hb _ => (run_mem ha).trans (run_mem hb).symm) h
  exact Transition.no_gap (side:=false) (V:=V) hx (by omega : 0<p) (by omega : 0<q) h

theorem base_two_run (hv : Ordered x y V) (h : Attained U V n) :
    ∀ k, 0<k → k≤n → Attained U V k := by
  obtain ⟨p,q,rfl⟩ := hv
  by_cases hx : x=y
  · subst y
    rw [←run_add] at h ⊢
    exact one_common_interval
      (fun _ _ ha _ _ hb => (run_mem ha).trans (run_mem hb).symm) h
  by_cases hp : p=0
  · simp only [hp,run_zero,List.nil_append] at h ⊢
    exact one_common_interval
      (fun _ _ ha _ _ hb => (run_mem ha).trans (run_mem hb).symm) h
  by_cases hq : q=0
  · simp only [hq,run_zero,List.append_nil] at h ⊢
    exact one_common_interval
      (fun _ _ ha _ _ hb => (run_mem ha).trans (run_mem hb).symm) h
  exact Transition.no_gap (side:=true) (V:=U) hx (by omega : 0<p) (by omega : 0<q) h

theorem either_two_run (hu : Ordered x y U ∨ Ordered x y V) (h : Attained U V n) :
    ∀ k, 0<k → k≤n → Attained U V k := by
  rcases hu with hu|hv
  · exact inserted_two_run hu h
  · exact base_two_run hv h

end Hughes.Gap
