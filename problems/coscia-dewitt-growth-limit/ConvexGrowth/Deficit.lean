import ConvexGrowth.Seam

/-! The losses from dense mergers can be recorded by the ordered
nonnegative deficits. They telescope on every pre-merger component. -/
namespace ConvexGrowth
open LocalConvex List

def deficits (k : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | a, b, c::t => (2*b+k-(a+c)) :: deficits k b c t

def restore (k : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | a, b, d::t =>
    let c := 2*b+k-(a+d)
    c :: restore k b c t

def endPair : ℕ → ℕ → List ℕ → ℕ × ℕ
  | a, b, [] => (a,b)
  | _, b, c::t => endPair b c t

variable {a b k z n : ℕ} {p : List ℕ}

theorem deficits_length (k a b : ℕ) (p : List ℕ) :
    (deficits k a b p).length = p.length := by
  induction p generalizing a b with
  | nil => rfl
  | cons c p ih => simp only [deficits,length_cons,ih]

theorem restore_deficits (h : Good k (a::b::p)) :
    restore k a b (deficits k a b p) = p := by
  induction p generalizing a b with
  | nil => rfl
  | cons c p ih =>
    obtain ⟨hl,ht⟩ := good_cons.mp h
    simp only [deficits,restore]
    rw [show 2*b+k-(a+(2*b+k-(a+c))) = c by omega,ih ht]

theorem telescope (h : Good k (a::b::p)) :
    (deficits k a b p).sum + a + (endPair a b p).2 =
    k*p.length + b + (endPair a b p).1 := by
  induction p generalizing a b with
  | nil => simp [deficits,endPair,Nat.add_comm]
  | cons c p ih =>
    obtain ⟨hl,ht⟩ := good_cons.mp h
    have := ih ht
    simp only [deficits,sum_cons,endPair,length_cons,Nat.mul_succ]
    omega

theorem endPair_closed (a b x y : ℕ) (p : List ℕ) :
    endPair a b (p++[x,y]) = (x,y) := by
  induction p generalizing a b with
  | nil => rfl
  | cons c p ih => exact ih b c

theorem cycle_sum (h : Cycle k a p z) :
    (deficits k z a (p++[z,a])).sum = k*(p.length+2) := by
  change Good k (z::a::(p++[z,a])) at h
  have hh := telescope h
  rw [endPair_closed,length_append,show [z,a].length=2 by rfl] at hh
  omega

theorem path_sum (h : Good k (a::b::p)) (hn : ∀ x ∈ a::b::p, x ≤ n) :
    (deficits k a b p).sum ≤ k*p.length+2*n := by
  have he : (endPair a b p).1 ≤ n := by
    clear h
    induction p generalizing a b with
    | nil => exact hn a (by simp)
    | cons c p ih => exact ih (a:=b) (b:=c) (by intro x hx; exact hn x (by simp [hx]))
  have hb := hn b (by simp)
  have := telescope h
  omega

end ConvexGrowth
