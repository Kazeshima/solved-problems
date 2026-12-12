import ConvexPatterns.Domino
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Position-wise slopes and the two boundary layers. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q : List ℕ} {a b k n i j m c : ℕ}

def entry (p : List ℕ) (i : ℕ) := p[i]?.getD 0

def slope (p : List ℕ) (i : ℕ) : ℤ := entry p (i+1) - (entry p i : ℤ)

theorem entry_eq (hi : i < p.length) : entry p i = p[i] := by
  simp [entry,getElem?_eq_getElem hi]

theorem entry_lt (hp : IsPerm k n p) (hi : i < n) : entry p i < n := by
  rw [entry_eq (show i < p.length by rwa [hp.length])]
  exact mem_range.mp (hp.1.mem_iff.mp (getElem_mem _))

theorem slope_succ (hp : IsPerm k n p) (hi : i+2 < n) :
    slope p (i+1) ≤ slope p i + k := by
  have hh : i+2 < p.length := by rwa [hp.length]
  have hg := hp.2
  rw [← take_append_drop i p] at hg
  rw [drop_eq_getElem_cons (by omega : i < p.length),
      drop_eq_getElem_cons (by omega : i+1 < p.length),
      drop_eq_getElem_cons hh] at hg
  have ht := hg _ _ _ _ _ rfl
  simp only [slope,entry_eq (show i < p.length by omega),
    entry_eq (show i+1 < p.length by omega),entry_eq hh]
  omega

theorem slope_guard (hp : IsPerm k n p) (hij : i ≤ j) (hj : j+1 < n) :
    slope p j ≤ slope p i + k * ((j:ℤ)-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have := ih (by omega)
    have := slope_succ hp hj
    push_cast
    linarith

theorem slope_interval (p : List ℕ) (a m : ℕ) (x y : ℤ)
    (h : ∀ i, a ≤ i → i < a+m → x ≤ slope p i ∧ slope p i ≤ y) :
    m*x ≤ (entry p (a+m):ℤ) - entry p a ∧
      (entry p (a+m):ℤ) - entry p a ≤ m*y := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hl,hu⟩ := ih (fun i hi hi' => h i hi (by omega))
    obtain ⟨hs,ht⟩ := h (a+m) (by omega) (by omega)
    unfold slope at hs ht
    rw [show a+(m+1)=a+m+1 by omega]
    push_cast
    constructor <;> linarith

end ConvexPatterns
