import Singleton.Pattern
import Singleton.Rotation

/-!
# Breaks in the inserted word and its cyclic rotations

All cyclic breaks lie in one interval of length p. Even after a
rotation, two breaks cannot be p or more apart in both directions.
-/

namespace Hughes.Pattern

variable {α : Type} {u v w : List α} {f : Nat → Option α}
  {p q H J K D : Nat} (m : Pattern u v w f p q H J K D)

include m

theorem break_position {t : Nat} (h : Break u p t) (ht : t+p < u.length) :
    ∃ x, Defect f p q x ∧ t = H-p+x := by
  have hm := m.shape
  by_cases h₁ : t+p < H
  · exfalso
    apply h
    rw [m.left _ (by omega),m.left _ h₁,Nat.add_comm t p,m.sp]
  by_cases h₂ : H ≤ t
  · exfalso
    apply h
    have e₁ : u[t]? = f (t-(H-q)) := by
      rw [← m.right _ (by omega),Nat.add_sub_of_le (by omega : H-q ≤ t)]
    have e₂ : u[t+p]? = f (p+(t-(H-q))) := by
      rw [← m.right _ (by omega),show H-q+(p+(t-(H-q))) = t+p by omega]
    rw [e₁,e₂,m.sp]
  let x := t-(H-p)
  have he : t = H-p+x := by unfold x; omega
  refine ⟨x,⟨by omega,?_⟩,he⟩
  intro hh
  apply h
  rw [he,m.left _ (by omega),show H-p+x+p = H-q+(q+x) by omega,
    m.right _ (by omega),m.sH.sub m.sp (by omega),hh]

theorem cyclic_position {t : Nat} (h : stream u t ≠ stream u (t+p)) :
    H-p ≤ t%u.length ∧ t%u.length < H := by
  have hm := m.shape
  have ht := Nat.mod_lt t (by omega : u.length > 0)
  unfold stream at h
  rw [← Nat.mod_add_mod t u.length p] at h
  by_cases h₁ : t%u.length+p < u.length
  · rw [Nat.mod_eq_of_lt h₁] at h
    obtain ⟨x,hx,he⟩ := m.break_position h h₁
    have := hx.1
    omega
  exfalso
  apply h
  let x := t%u.length+p-u.length
  have he : x = t%u.length+p-u.length := rfl
  rw [Nat.mod_eq_sub_mod (show t%u.length+p ≥ u.length by omega),
    Nat.mod_eq_of_lt (by omega : t%u.length+p-u.length < u.length),
    m.left (t%u.length+p-u.length) (by omega)]
  exact (show u[t%u.length]? = f x by
    rw [← m.last x (by omega),show u.length-p+x = t%u.length by omega])

theorem separated {s δ : Nat} (hs : p ≤ δ) (ht : δ+p ≤ u.length)
    (h₁ : stream u s ≠ stream u (s+p))
    (h₂ : stream u (s+δ) ≠ stream u (s+δ+p)) : False := by
  have hm := m.shape
  have a := m.cyclic_position h₁
  have b := m.cyclic_position h₂
  have e := Nat.mod_add_mod s u.length δ
  by_cases he : s%u.length+δ < u.length
  · rw [Nat.mod_eq_of_lt he] at e
    omega
  · rw [Nat.mod_eq_sub_mod (show s%u.length+δ ≥ u.length by omega),
      Nat.mod_eq_of_lt (by omega : s%u.length+δ-u.length < u.length)] at e
    omega

theorem no_far_pair {z : List α} {x d a δ : Nat}
    (h : ∀ t < u.length, z[a+t]? = stream u (d+t)) (hs : p ≤ δ)
    (hl : a ≤ x) (ht : x+δ+p < a+u.length)
    (h₁ : Break z p x) (h₂ : Break z p (x+δ)) : False := by
  apply m.separated (s:=d+(x-a)) (δ:=δ) hs (by omega)
  · intro hn
    apply h₁
    rw [show x = a+(x-a) by omega,Nat.add_assoc,h _ (by omega),h _ (by omega),
      ← Nat.add_assoc,hn]
  · intro hn
    apply h₂
    rw [show x+δ = a+(x-a+δ) by omega,Nat.add_assoc,h _ (by omega),h _ (by omega),
      ← Nat.add_assoc d (x-a+δ) p,← Nat.add_assoc d (x-a) δ,hn]

end Hughes.Pattern
