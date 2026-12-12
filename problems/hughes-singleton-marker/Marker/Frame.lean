import Marker.Anchor

/-!
# A central gap and its two flanking letters

The right contexts are stored in reverse. This makes the arguments
for the two outer regions literal instances of the same lemmas.
-/

namespace Hughes.Gap
variable {α : Type} {x y z t : α} {a b s w l r : List α} {c i j p d f : Nat}

def flank (x : α) (a : List α) (z : α) (i : Nat) := a++z::run x i

def frame (x : α) (a : List α) (z : α) (c : Nat) (t : α) (b : List α) :=
  a++z::(run x c++t::b.reverse)

def patternWord (x y : α) (s : List α) (z : α) (i j : Nat) (t : α) (w : List α) :=
  flank x s z i ++ y::(flank x w t j).reverse

theorem frame_split (x : α) (a : List α) (z : α) (i j : Nat) (t : α) (b : List α) :
    frame x a z (i+j) t b = flank x a z i ++ (flank x b t j).reverse := by
  simp [frame,flank,run_add]

@[simp] theorem frame_reverse (x : α) (a : List α) (z : α) (i : Nat) (t : α) (b : List α) :
    (frame x a z i t b).reverse = frame x b t i z a := by
  simp [frame]

@[simp] theorem pattern_reverse (x y : α) (s : List α) (z : α) (i j : Nat)
    (t : α) (w : List α) :
    (patternWord x y s z i j t w).reverse = patternWord x y w t j i z s := by
  simp [patternWord]

theorem pattern_unfold (x y : α) (s : List α) (z : α) (i j : Nat) (t : α) (w : List α) :
    patternWord x y s z i j t w = s++z::(run x i++y::(run x j++t::w.reverse)) := by
  simp [patternWord,flank]

/-- These conditions exclude a marker strictly to the right of t.
The number f counts inserted x's still available after reading s. -/
def Blocked (x y : α) (c : Nat) (t : α) (b : List α) (i j f : Nat) :=
  t ≠ y ∨ i < c ∨ (b.getLast? = some x ∧ j = 0) ∨
    (b.getLast? ≠ some x ∧ c+f < i+j)

variable [DecidableEq α]

theorem past_impossible (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (he : Expansion x a s p d) (hb : l++r = frame x a z c t b)
    (hh : Weave (run x (p+f)) l (s++z::(run x i++y::(run x j++t::w))))
    (hstop : Blocked x y c t b i j f) : False := by
  obtain ⟨_,v,m,hv,hm,_,hm'⟩ := anchor (x:=x) hh hb he.other_eq hz hz
  obtain ⟨rfl,u,n,hu,hn,hle,he'⟩ := anchor (x:=x) (a:=run x c) hm hv.symm (by simp) hy ht
  have hc := head_run_cost hn ht hu.symm
  rw [List.head?_reverse] at hc
  rw [run_len,run_len] at he'
  have := he.length
  rcases hstop with h|h|⟨h,h'⟩|⟨h,h'⟩
  · exact h rfl
  · omega
  · have := hc.2 h
    omega
  · have := hc.1 h
    omega

end Hughes.Gap
