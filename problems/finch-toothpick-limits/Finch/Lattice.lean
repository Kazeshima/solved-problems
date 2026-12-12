import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Abel

/-!
The one-neighbor growth process on an abelian group. A direction set
is symmetric, reverses a two-coloring, and has distinct classes modulo
the doubled group except for opposite directions.
-/

namespace Finch

variable {G : Type} [AddCommGroup G]

def dbl (x : G) := x+x

structure Lattice (G : Type) [AddCommGroup G] where
  dirs : Set G
  finite : dirs.Finite
  neg : ∀ {d}, d ∈ dirs → -d ∈ dirs
  inject : Function.Injective (dbl : G → G)
  separate : ∀ {x y d e}, d ∈ dirs → e ∈ dirs →
    dbl x+d = dbl y+e → d = e ∨ d = -e
  color : G → Bool
  even : ∀ x, color (dbl x) = false
  flip : ∀ x {d}, d ∈ dirs → color (x+d) = !(color x)

namespace Lattice

variable (L : Lattice G) {s t : Set G} {x d e : G}

/-- One simultaneous update. Old points stay on. -/
def step (s : Set G) : Set G :=
  s ∪ {x | ∃! d, d ∈ L.dirs ∧ x+d ∈ s}

/-- Zero-based time. The singleton is stage one in the OEIS convention. -/
def active : ℕ → Set G
  | 0 => {0}
  | n+1 => L.step (active n)

/-- Counts indexed by the usual stage number, with the empty stage zero. -/
noncomputable def count : ℕ → ℕ
  | 0 => 0
  | n+1 => (L.active n).ncard

theorem mem_step : x ∈ L.step s ↔ x ∈ s ∨ ∃! d, d ∈ L.dirs ∧ x+d ∈ s := Iff.rfl

theorem step_extends : s ⊆ L.step s := fun _ h => .inl h

theorem active_mono : Monotone L.active :=
  monotone_nat_of_le_succ (fun _ => L.step_extends)

theorem origin (n : ℕ) : 0 ∈ L.active n :=
  L.active_mono (Nat.zero_le n) (show (0:G) ∈ L.active 0 from rfl)

theorem active_finite (n : ℕ) : (L.active n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    have h := ih.union ((ih.prod L.finite).image (fun p => p.1-p.2))
    apply h.subset
    intro x hx
    rcases hx with h₁ | ⟨d,⟨hd,hx⟩,_⟩
    · exact .inl h₁
    · exact .inr ⟨(x+d,d),⟨hx,hd⟩,add_sub_cancel_right _ _⟩

theorem fresh_parent {n : ℕ} (h : x ∈ L.active (n+1)) (ho : x ∉ L.active n) :
    ∃! d, d ∈ L.dirs ∧ x+d ∈ L.active n :=
  (L.mem_step.mp h).resolve_left ho

theorem no_self (h : d ∈ L.dirs) : d ≠ 0 := by
  rintro rfl
  have hh := L.flip 0 h
  simp at hh

theorem opp_ne (h : d ∈ L.dirs) : d ≠ -d := by
  intro he
  apply L.no_self h
  apply L.inject
  unfold dbl
  calc d+d = d + -d := by rw [← he]
       _ = 0+0 := by abel

end Lattice
end Finch
