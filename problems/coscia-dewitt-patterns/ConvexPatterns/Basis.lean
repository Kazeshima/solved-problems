import ConvexPatterns.Minimal

/-! The canonical basis of the consecutive-pattern closure. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q r : List ℕ} {n m k : ℕ}

theorem Consecutive.refl (p : List ℕ) : Consecutive p p := ⟨id,[],[],strictMono_id,by simp⟩

theorem Consecutive.trans (h : Consecutive p q) (h' : Consecutive q r) : Consecutive p r := by
  obtain ⟨g,u,v,hg,rfl⟩ := h'
  obtain ⟨f,l,s,hf,rfl⟩ := h
  exact ⟨g ∘ f,u++l.map g,s.map g++v,hg.comp hf,by simp⟩

theorem Realized.mono (h : Realized k q) (hp : Consecutive p q) : Realized k p := by
  obtain ⟨n,r,hr,hq⟩ := h
  exact ⟨n,r,hr,hp.trans hq⟩

theorem Consecutive.eq_of_le (hp : p ~ range n) (hq : q ~ range m)
    (h : Consecutive q p) (h' : n ≤ m) : q = p := by
  obtain ⟨g,u,v,hg,he⟩ := h
  have hn := hp.length_eq
  have hm := hq.length_eq
  rw [length_range] at hn hm
  rw [he,length_append,length_append,length_map] at hn
  have hu : u = [] := length_eq_zero_iff.mp (by omega)
  have hv : v = [] := length_eq_zero_iff.mp (by omega)
  have ha : n=m := by omega
  subst m u v
  simp only [nil_append,append_nil] at he
  rw [he] at hp ⊢
  apply Eq.trans (map_id q).symm
  apply map_congr_left
  intro i hi
  change i = g i
  have hi' := mem_range.mp (hq.mem_iff.mp hi)
  have hh : g (n-1) < n := mem_range.mp (hp.mem_iff.mp
    (mem_map.mpr ⟨n-1,hq.mem_iff.mpr (mem_range.mpr (by omega)),rfl⟩))
  have hs := slope_lower (g:=fun j => g (i+j))
    (fun _ _ h' => hg (Nat.add_lt_add_left h' i)) (n-1-i)
  rw [show i+(n-1-i)=n-1 by omega,Nat.add_zero] at hs
  have := slope_lower hg i
  omega

def basis (k : ℕ) : Set (List ℕ) := {p | ∃ n, p ~ range n ∧ Minimal k p}

def avoids (s : Set (List ℕ)) (p : List ℕ) := ∀ q ∈ s, ¬Consecutive q p

theorem basis_iff (hp : p ~ range n) : Realized k p ↔ avoids (basis k) p := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    constructor
    · rintro hr q ⟨m,hq,hb⟩ hc
      exact hb.1 (hr.mono hc)
    · intro ha
      by_contra hb
      refine ha p ⟨n,hp,hb,?_⟩ (.refl p)
      intro m q hq hm hc
      have hh := hp.length_eq
      rw [length_range] at hh
      apply (ih m (by omega) hq).mpr
      exact fun r hr h => ha r hr (h.trans hc)

theorem basis_subset {s : Set (List ℕ)}
    (hs : ∀ q ∈ s, ∃ n, q ~ range n)
    (he : ∀ n p, p ~ range n → (Realized k p ↔ avoids s p)) : basis k ⊆ s := by
  rintro p ⟨n,hp,hb⟩
  have hh : ¬ avoids s p := mt (he n p hp).mpr hb.1
  unfold avoids at hh
  push_neg at hh
  obtain ⟨q,hq,hc⟩ := hh
  obtain ⟨m,hm⟩ := hs q hq
  have h : n ≤ m := by
    by_contra h'
    have hh := hp.length_eq
    rw [length_range] at hh
    exact (he m q hm).mp (hb.2 m q hm (by omega) hc) q hq (.refl _)
  rwa [← hc.eq_of_le hp hm h]

end ConvexPatterns
