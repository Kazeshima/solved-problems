import ConvexPatterns.Guard

/-! The adjusted slopes are strictly increasing. -/
namespace ConvexPatterns
open LocalConvex List

variable {p q : List ℕ} {a b k n i j m c : ℕ}

def budget (k m b : ℕ) := b+k*m
def room (k m b c : ℕ) := (k+1)*c+2*budget k m b
def symbol (k m b : ℕ) (p : List ℕ) (i : ℕ) :=
  (((k:ℤ)+1)*i + budget k m b - slope p (m+i)).toNat

theorem symbol_exact (hp : IsPerm k n p) (hb : n ≤ (m+1)*b) (hi : m+i+1 < n) :
    (symbol k m b p i : ℤ) = ((k:ℤ)+1)*i + budget k m b - slope p (m+i) := by
  apply Int.toNat_of_nonneg
  have hh := upper_slope hp (show m ≤ m+i by omega) hi hb
  unfold budget
  push_cast
  nlinarith

theorem symbol_strict (hp : IsPerm k n p) (hb : n ≤ (m+1)*b) (hi : m+i+2 < n) :
    symbol k m b p i < symbol k m b p (i+1) := by
  have hs := slope_succ hp hi
  rw [← Int.ofNat_lt,symbol_exact hp hb (by omega),symbol_exact hp hb (by omega)]
  rw [show m+(i+1)=m+i+1 by omega]
  push_cast
  linarith

theorem symbol_bound (hp : IsPerm k n p) (hb : n ≤ (m+1)*b)
    (hn : m+c+1+m ≤ n) (hi : i < c) : symbol k m b p i < room k m b c := by
  have hh := lower_slope hp (i:=m+i) (by omega) hb
  rw [← Int.ofNat_lt,symbol_exact hp hb (by omega)]
  unfold room budget
  push_cast
  have : (i:ℤ) < c := by omega
  nlinarith

theorem symbol_inj (hp : IsPerm k n p) (hq : IsPerm k n q) (hb : n ≤ (m+1)*b)
    (hi : m+i+1 < n) (hs : symbol k m b p i = symbol k m b q i)
    (he : entry p (m+i) = entry q (m+i)) : entry p (m+i+1) = entry q (m+i+1) := by
  have hh := congrArg (fun t : ℕ => (t:ℤ)) hs
  dsimp only at hh
  rw [symbol_exact hp hb hi,symbol_exact hq hb hi] at hh
  unfold slope at hh
  omega

end ConvexPatterns
