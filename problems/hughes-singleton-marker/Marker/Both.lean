import Marker.Exterior
import NoGap.Dual

/-!
# No gaps with at most one exceptional letter in either source

The other word and the alphabet are unrestricted. A zero-length
source is covered by the same statement.
-/

namespace Hughes.Gap
variable {α : Type} {x y : α} {u v : List α} {p q n : Nat}

theorem base_marker_interval (h : Attained v (run x p++[y]++run x q) n) :
    ∀ k, 0 < k → k ≤ n → Attained v (run x p++[y]++run x q) k := by
  classical
  by_cases hy : y=x
  · subst y
    rw [← run_end,← run_add] at h ⊢
    exact one_common_interval
      (fun _ _ ha _ _ hb => (run_mem ha).trans (run_mem hb).symm) h
  by_cases hp : p=0
  · subst p
    simpa using base_initial_interval (x:=x) (y:=y) (p:=q) h
  by_cases hq : q=0
  · subst q
    simp only [run_zero,List.append_nil] at h ⊢
    exact base_terminal_interval h
  intro k hk hkn
  by_cases he : k=n
  · subst k
    exact h
  by_cases h₁ : k=1
  · subst k
    exact one_attained _ _
  by_cases h₂ : k=2
  · subst k
    exact no_gap_two h (by omega)
  by_cases hv : k < other x v
  · exact base_interior hy (by omega) (by omega) h (by omega) (by omega) hv
  obtain ⟨w,hw⟩ := h
  have hh := base_marker_bound hw
  rw [show n=other x v+1 by omega] at hw
  rw [show k=other x v by omega]
  exact exterior hy hw (by omega)

variable [DecidableEq α]

theorem single_exception (h : other x u ≤ 1) :
    u = run x u.length ∨ ∃ p y q, u = run x p++[y]++run x q := by
  by_cases hu : other x u = 0
  · exact Or.inl (zero_other hu)
  obtain ⟨p,y,w,he,hy⟩ := first_other (by omega : 0 < other x u)
  rw [he] at h
  simp [other,hy] at h
  refine Or.inr ⟨p,y,w.length,?_⟩
  rw [he,←zero_other (by omega : other x w=0),List.append_assoc,List.singleton_append]

theorem either_marker_interval (hu : other x u ≤ 1 ∨ other x v ≤ 1) (h : Attained u v n) :
    ∀ k, 0 < k → k ≤ n → Attained u v k := by
  rcases hu with hu|hv
  · rcases single_exception hu with he|⟨p,y,q,rfl⟩
    · exact one_common_interval (fun _ ha _ _ hb _ =>
        (run_mem (he ▸ ha : _ ∈ run x u.length)).trans
          (run_mem (he ▸ hb : _ ∈ run x u.length)).symm) h
    · exact marker_interval h
  · rcases single_exception hv with he|⟨p,y,q,rfl⟩
    · exact one_common_interval (fun _ _ ha _ _ hb =>
        (run_mem (he ▸ ha : _ ∈ run x v.length)).trans
          (run_mem (he ▸ hb : _ ∈ run x v.length)).symm) h
    · exact base_marker_interval h

end Hughes.Gap
