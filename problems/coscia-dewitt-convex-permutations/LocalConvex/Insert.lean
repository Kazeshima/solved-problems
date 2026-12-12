import LocalConvex.Shape

/-! Inserting a new minimum at the left, and the three boundary statistics. -/
namespace LocalConvex
open List

def enter (p : List ℕ) := 0 :: p.map Nat.succ
def turn (p : List ℕ) := enter p.reverse
def front : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

def need : List ℕ → ℕ
  | a :: b :: _ => b - 2*a
  | _ => 0

def S (p : List ℕ) := front p.reverse
def D (p : List ℕ) := need p - 1
def E (p : List ℕ) := need p.reverse

variable {k n : ℕ} {p q : List ℕ}

theorem enter_injective : Function.Injective enter := by
  intro p q h
  exact (map_injective_iff.mpr Nat.succ_injective) (cons.inj h).2

theorem turn_injective : Function.Injective turn := by
  intro p q h
  simpa using congrArg List.reverse (enter_injective h)

theorem enter_good : Good k (enter p) ↔ Good k p ∧ need p ≤ k + 1 := by
  match p with
  | [] => exact iff_of_true (good_short (by decide)) ⟨good_short (by decide), Nat.zero_le _⟩
  | [a] =>
    exact iff_of_true (good_short (by simp [enter])) ⟨good_short (by simp), Nat.zero_le _⟩
  | a :: b :: r =>
    change Good k (0 :: a.succ :: b.succ :: r.map Nat.succ) ↔ _
    rw [good_cons]
    change _ ∧ Good k ((a :: b :: r).map Nat.succ) ↔ _
    rw [good_succ, need, and_comm]
    exact and_congr Iff.rfl (by omega)

theorem enter_perm (h : p ~ range n) : enter p ~ range (n+1) := by
  rw [range_succ_eq_map]
  exact (h.map _).cons _

theorem enter_spec (h : IsPerm k n p) :
    IsPerm k (n+1) (enter p) ↔ D p ≤ k := by
  rw [IsPerm, and_iff_right (enter_perm h.1), enter_good, and_iff_right h.2, D]
  omega

theorem turn_spec (h : IsPerm k n p) :
    IsPerm k (n+1) (turn p) ↔ E p ≤ k+1 := by
  rw [turn, enter_spec h.rev, E, D]
  omega

theorem enter_s (h : 2 ≤ p.length) : S (enter p) = S p + 1 := by
  rw [S,enter,reverse_cons,← map_reverse,S]
  cases e : p.reverse with
  | nil =>
    have hl : 2 ≤ p.reverse.length := by simpa
    rw [e] at hl
    simp at hl
  | cons => rfl

theorem enter_e (h : 2 ≤ p.length) : E (enter p) = E p - 1 := by
  rw [E,enter,reverse_cons,← map_reverse,E]
  have hl : 2 ≤ p.reverse.length := by simpa
  match he : p.reverse with
  | [] | [_] => rw [he] at hl; simp at hl
  | a :: b :: t => simp [need]; omega

@[simp] theorem enter_d : D (enter p) = front p := by
  cases p <;> simp [D,enter,need,front]

@[simp] theorem turn_d : D (turn p) = S p := enter_d

theorem turn_s (h : 2 ≤ p.length) (e : Start p) : S (turn p) = 1 := by
  rw [turn,enter_s (by simpa),S,reverse_reverse]
  obtain ⟨_,rfl⟩ := e
  rfl

theorem turn_e (h : 2 ≤ p.length) : E (turn p) = D p := by
  rw [turn,enter_e (by simpa),E,reverse_reverse,D]

theorem start_front (h : Start p) : front p = 0 := by
  obtain ⟨_,rfl⟩ := h
  rfl

theorem peel (h : IsPerm k (n+1) q) (e : Start q) :
    ∃ p, IsPerm k n p ∧ enter p = q := by
  obtain ⟨r,rfl⟩ := e
  have ht := h.1
  rw [range_succ_eq_map] at ht
  have hr := ht.cons_inv
  have hm : (r.map Nat.pred).map Nat.succ = r := by
    rw [map_map]
    conv_rhs => rw [← List.map_id r]
    apply List.map_congr_left
    intro x hx
    have := hr.mem_iff.mp hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp this
    rfl
  have hp := hr.map Nat.pred
  have perm : r.map Nat.pred ~ range n := by
    simpa [map_map,Function.comp_def] using hp
  have he : enter (r.map Nat.pred) = 0 :: r := by rw [enter,hm]
  exact ⟨_,⟨perm,(enter_good.mp (he.symm ▸ h.2)).1⟩,he⟩

end LocalConvex
