import LocalConvex.Shape
import Mathlib.Tactic.Linarith

/-! The shortest forbidden consecutive patterns. -/
namespace ConvexPatterns
open LocalConvex List
open scoped Classical
noncomputable section

def Consecutive (p q : List ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (l r : List ℕ), StrictMono g ∧ q = l ++ p.map g ++ r

def Realized (k : ℕ) (p : List ℕ) : Prop :=
  ∃ n q, IsPerm k n q ∧ Consecutive p q

def forbidden (k n : ℕ) :=
  ((range n).permutations.toFinset).filter (fun p => ¬Realized k p)

def Triple (x y : ℕ) (p : List ℕ) : Prop := ∃ l r, p = l ++ x::0::y::r

def extremes (m k x y : ℕ) : Prop :=
  x < m+3 ∧ y < m+3 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ k < x+y

variable {p q l r : List ℕ} {a b c k m n : ℕ}

theorem mem_forbidden : p ∈ forbidden k n ↔ p ~ range n ∧ ¬Realized k p := by
  simp [forbidden,List.mem_permutations]

theorem realize_self (h : IsPerm k n p) : Realized k p :=
  ⟨n,p,h,id,[],[],strictMono_id,by simp⟩

theorem triple_bounds (h : (l ++ a::b::c::r) ~ range n) :
    a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hh := (nodup_append.mp (h.nodup_iff.mpr nodup_range)).2.1
  simp only [nodup_cons,mem_cons,not_or] at hh
  have h₁ := mem_range.mp (h.mem_iff.mp (by simp : a ∈ l ++ a::b::c::r))
  have h₂ := mem_range.mp (h.mem_iff.mp (by simp : b ∈ l ++ a::b::c::r))
  have h₃ := mem_range.mp (h.mem_iff.mp (by simp : c ∈ l ++ a::b::c::r))
  omega

theorem no_short (h : p ~ range n) (hk : 2*m+1 ≤ k) (hn : n < m+3) : Realized k p := by
  refine realize_self ⟨h,?_⟩
  rintro l a b c r rfl
  have := triple_bounds h
  omega

theorem shorter_empty (hk : 2*m+1 ≤ k) (hn : n < m+3) : forbidden k n = ∅ := by
  ext p
  refine iff_of_false ?_ (by simp)
  intro h
  obtain ⟨h₁,h₂⟩ := mem_forbidden.mp h
  exact h₂ (no_short h₁ hk hn)

theorem slope_lower {g : ℕ → ℕ} (h : StrictMono g) (j : ℕ) : g 0 + j ≤ g j := by
  induction j with
  | zero => omega
  | succ j ih => have : g j < g (j+1) := h (Nat.lt_succ_self j); omega

theorem forced {x y : ℕ} (h : Triple x y p) (hxy : k < x+y) : ¬ Realized k p := by
  obtain ⟨a,b,rfl⟩ := h
  rintro ⟨n,q,hq,g,u,v,hg,rfl⟩
  have hu := hq.2 (u++a.map g) (g x) (g 0) (g y) (b.map g++v) (by simp)
  have := slope_lower hg x
  have := slope_lower hg y
  omega

theorem shortest_iff (hp : p ~ range (m+3)) (hk : 2*m+1 ≤ k) :
    ¬Realized k p ↔ ∃ x y, extremes m k x y ∧ Triple x y p := by
  constructor
  · intro hn
    have hg : ¬Good k p := fun h => hn (realize_self ⟨hp,h⟩)
    unfold Good at hg
    push_neg at hg
    obtain ⟨l,a,b,c,r,rfl,hc⟩ := hg
    have hh := triple_bounds hp
    have hb : b = 0 := by omega
    subst b
    exact ⟨a,c,by unfold extremes; omega,l,r,rfl⟩
  · rintro ⟨x,y,hxy,ht⟩
    exact forced ht hxy.2.2.2.2.2

end
end ConvexPatterns
