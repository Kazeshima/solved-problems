import ConvexPatterns.Domino

/-! Independent permutations on short successive intervals, separated
by one entry apiece. -/
namespace ConvexPatterns
open LocalConvex List
open scoped Classical
noncomputable section

variable {p q l r : List ℕ} {a b k n h : ℕ}

def shift (a : ℕ) (p : List ℕ) := p.map (fun x => a+x)

theorem shift_cons (a b : ℕ) (p : List ℕ) : shift a (b::p) = (a+b)::shift a p := rfl

theorem shift_next (a : ℕ) (p : List ℕ) : shift (a+1) p = (shift a p).map Nat.succ := by
  rw [shift,shift,map_map]
  apply map_congr_left
  intro i hi
  simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

theorem shift_good (a k : ℕ) (p : List ℕ) : Good k (shift a p) ↔ Good k p := by
  induction a with
  | zero => simp [shift]
  | succ a ih => rw [shift_next,good_succ,ih]

theorem shift_perm (a : ℕ) (hp : p ~ range n) : shift a p ~ range' a n := by
  have hh : shift a (range n) = range' a n := by
    induction a with
    | zero => simp [shift,range_eq_range']
    | succ a ih =>
      rw [shift_next,ih,range'_succ_left]
  rw [← hh]
  exact hp.map _

theorem shift_inj (hp : shift a p = shift a q) : p = q :=
  map_injective_iff.mpr (fun _ _ h => Nat.add_left_cancel h) hp

theorem good_lower_first (hp : Good k (b::p)) (hab : a ≤ b) : Good k (a::p) := by
  match p with
  | [] | [_] => exact good_short (by simp)
  | x::y::r =>
    obtain ⟨hb,hh⟩ := good_cons.mp hp
    exact good_cons.mpr ⟨by omega,hh⟩

theorem prefix_bound (hk : 2*h ≤ k+1) (ha : a < h)
    (hp : ∀ x ∈ p, x < h) (hr : Good k (h::r)) (hb : ∀ x s, r = x::s → x ≤ 2*h) :
    Good k (a::p++h::r) := by
  induction p generalizing a with
  | nil =>
    cases r with
    | nil => exact good_short (by simp)
    | cons x s =>
      have := hb _ _ rfl
      exact good_cons.mpr ⟨by omega,hr⟩
  | cons x s ih =>
    have hx := hp x (by simp)
    have ht := ih hx (fun y hy => hp _ (by simp [hy]))
    cases s with
    | nil => exact good_cons.mpr ⟨by omega,ht⟩
    | cons y s =>
      have := hp y (by simp)
      exact good_cons.mpr ⟨by omega,ht⟩

end
end ConvexPatterns
