import Marker.Charge

/-!
# Aligning non-x letters in an expansion

The number of preceding non-x letters identifies an occurrence.
The prefix lengths determine exactly how many added copies remain.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {a b s t l r v w : List α} {p q : Nat}

theorem head_run_cost (h : Weave (run x p) v (run x q++z::w)) (hz : z ≠ x)
    (hb : v++r = b) :
    (b.head? ≠ some x → q ≤ p) ∧ (b.head? = some x → 0 < q) := by
  obtain ⟨i,j,a,c,hu,hv,hl,hr⟩ := h.split (a:=run x q) (b:=z::w) rfl
  obtain ⟨hi,hj,hp⟩ := split_run hu.symm
  obtain ⟨_,ha,hq⟩ := hl.run_output
  have he : b = run x a.length++(c++r) := by rw [← hb,hv,← ha,List.append_assoc]
  constructor
  · intro hn
    cases hm : a.length with
    | zero => omega
    | succ k =>
      rw [hm,run_succ] at he
      exact False.elim (hn (by rw [he]; rfl))
  · intro hh
    by_cases h₀ : a.length = 0
    · rw [h₀,run_zero,List.nil_append] at he
      cases hr with
      | @left u _ _ z hr =>
        exact False.elim (hz (run_mem (n:=(z::u).length) (by rw [← hj]; simp)))
      | right z hr =>
        rw [he] at hh
        exact False.elim (hz (Option.some.inj hh))
    · omega

variable [DecidableEq α]

theorem other_reverse (x : α) (v : List α) : other x v.reverse = other x v := by
  induction v with
  | nil => rfl
  | cons z v ih => simp [other,ih,Nat.add_comm]

theorem match_nonx (h : a++z::v = b++y::w) (h₀ : other x a = other x b)
    (hz : z ≠ x) (hy : y ≠ x) : a = b ∧ z = y ∧ v = w := by
  have hh : a = b := by
    rcases List.append_eq_append_iff.mp h with ⟨t,rfl,ht⟩|⟨t,rfl,ht⟩
    · cases t with
      | nil => simp
      | cons q t =>
        obtain rfl : z = q := (List.cons.inj ht).1
        simp [other,hz] at h₀
    · cases t with
      | nil => simp
      | cons q t =>
        obtain rfl : y = q := (List.cons.inj ht).1
        simp [other,hy] at h₀
  subst b
  exact ⟨rfl,List.cons.inj (List.append_cancel_left h)⟩

theorem beyond (h : a++z::v = b++y::w) (h₀ : other x a < other x b) :
    ∃ t, b = a++z::t := by
  rcases List.append_eq_append_iff.mp h with ⟨t,rfl,ht⟩|⟨t,rfl,ht⟩
  · cases t with
    | nil => simp at h₀
    | cons q t =>
      obtain rfl : z = q := (List.cons.inj ht).1
      exact ⟨t,rfl⟩
  · rw [other_append] at h₀
    omega

theorem anchor (h : Weave (run x p) l (s++y::t)) (hb : l++r = a++z::v)
    (h₀ : other x s = other x a) (hy : y ≠ x) (hz : z ≠ x) :
    y = z ∧ ∃ c m, v = c++r ∧ Weave (run x m) c t ∧ m ≤ p ∧ m+s.length = p+a.length := by
  obtain ⟨i,j,b,c,hu,hl,hs,ht⟩ := h.split (a:=s) (b:=y::t) rfl
  obtain ⟨hi,hj,hp⟩ := split_run hu.symm
  rw [hi] at hs
  obtain ⟨d,hd⟩ := hs.expand
  have hh : other x b = other x a := hd.other_eq.symm.trans h₀
  cases ht with
  | @left u _ _ y ht =>
    exact False.elim (hy (run_mem (n:=(y::u).length) (by rw [← hj]; simp)))
  | @right u c t y ht =>
    rw [hl,List.append_assoc,List.cons_append] at hb
    obtain ⟨rfl,rfl,rfl⟩ := match_nonx hb hh hy hz
    refine ⟨rfl,c,j.length,rfl,?_,?_⟩
    · rw [← hj]
      exact ht
    · have := hd.length
      omega

end Hughes.Gap
