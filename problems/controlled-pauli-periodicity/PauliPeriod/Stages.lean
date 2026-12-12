import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Group

/-! Clifford hierarchy in a group with a distinguished Pauli subgroup.
The offset in `Stage` makes Pauli gates stage zero and level one. -/

namespace PauliPeriod

variable {G H : Type} [Group G] [Group H]

def Stage (P : Subgroup G) : ℕ → G → Prop
  | 0, g => g ∈ P
  | k+1, g => ∀ x ∈ P, Stage P k (g*x*g⁻¹)

def Level (P : Subgroup G) (k : ℕ) (g : G) := 0 < k ∧ Stage P (k-1) g

def ExactLevel (P : Subgroup G) (k : ℕ) (g : G) :=
  Level P k g ∧ ¬ Level P (k-1) g

def Period (P : Subgroup G) (m : ℕ) (g : G) :=
  g^(2^m) ∈ P ∧ ∀ t < m, g^(2^t) ∉ P

variable {P : Subgroup G} {Q : Subgroup H} {k l m : ℕ} {g h : G}

@[simp] theorem stage_zero : Stage P 0 g ↔ g ∈ P := Iff.rfl

theorem stage_succ : Stage P (k+1) g ↔ ∀ x ∈ P, Stage P k (g*x*g⁻¹) := Iff.rfl

@[simp] theorem level_succ : Level P (k+1) g ↔ Stage P k g := by
  simp [Level]

theorem Stage.step (u : Stage P k g) : Stage P (k+1) g := by
  induction k generalizing g with
  | zero =>
    rw [stage_zero] at u
    exact fun _ hx => P.mul_mem (P.mul_mem u hx) (P.inv_mem u)
  | succ k ih =>
    rw [stage_succ] at u ⊢
    exact fun x hx => ih (u x hx)

theorem Stage.mono (u : Stage P k g) (e : k ≤ l) : Stage P l g := by
  induction e with
  | refl => exact u
  | step _ ih => exact ih.step

theorem Level.mono (u : Level P k g) (e : k ≤ l) : Level P l g :=
  ⟨u.1.trans_le e,u.2.mono (Nat.sub_le_sub_right e _)⟩

theorem pauli_up (x : g ∈ P) : Stage P k g :=
  (stage_zero.mpr x).mono (Nat.zero_le _)

theorem Stage.right (u : Stage P k g) (e : h ∈ P) : Stage P k (g*h) := by
  cases k with
  | zero => exact P.mul_mem u e
  | succ k =>
    rw [stage_succ] at u ⊢
    intro x hx
    rw [show g*h*x*(g*h)⁻¹ = g*(h*x*h⁻¹)*g⁻¹ by group]
    exact u _ (P.mul_mem (P.mul_mem e hx) (P.inv_mem e))

theorem Stage.right_clifford (u : Stage P (k+1) g) (e : Stage P 1 h) :
    Stage P (k+1) (g*h) := by
  rw [stage_succ] at u e ⊢
  intro x hx
  rw [show g*h*x*(g*h)⁻¹ = g*(h*x*h⁻¹)*g⁻¹ by group]
  exact u _ (e x hx)

theorem Stage.conj (u : Stage P k g) (e : Stage P 1 h) (v : Stage P 1 h⁻¹) :
    Stage P k (h*g*h⁻¹) := by
  induction k generalizing g with
  | zero => exact stage_succ.mp e g u
  | succ k ih =>
    rw [stage_succ] at u ⊢
    intro x hx
    rw [show h*g*h⁻¹*x*(h*g*h⁻¹)⁻¹ = h*(g*(h⁻¹*x*h)*g⁻¹)*h⁻¹ by group]
    exact ih (u _ (by simpa only [inv_inv,stage_zero] using stage_succ.mp v x hx))

theorem Stage.left_clifford (u : Stage P (k+1) g) (e : Stage P 1 h)
    (v : Stage P 1 h⁻¹) : Stage P (k+1) (h*g) := by
  rw [stage_succ] at u ⊢
  intro x hx
  rw [show h*g*x*(h*g)⁻¹ = h*(g*x*g⁻¹)*h⁻¹ by group]
  exact (u x hx).conj e v

def bracket (g h : G) := g*h*g⁻¹*h⁻¹

theorem stage_bracket :
    Stage P (k+1) g ↔ ∀ x ∈ P, Stage P k (bracket g x) := by
  rw [stage_succ]
  refine ⟨fun u x hx => (u x hx).right (P.inv_mem hx), ?_⟩
  intro u x hx
  simpa only [bracket, inv_mul_cancel_right] using (u x hx).right hx

theorem period_succ :
    Period P (m+1) g ↔ g^(2^(m+1)) ∈ P ∧ g^(2^m) ∉ P := by
  refine ⟨fun h => ⟨h.1,h.2 m (by omega)⟩, ?_⟩
  rintro ⟨h,e⟩
  refine ⟨h,fun t ht a => e ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ht)
  rw [pow_add, pow_mul]
  exact P.pow_mem a _

theorem stage_map (φ : G →* H) (i : Function.Injective φ) (p : P.map φ = Q) :
    Stage Q k (φ g) ↔ Stage P k g := by
  subst Q
  induction k generalizing g with
  | zero =>
    exact ⟨fun ⟨x,hx,e⟩ => i e ▸ hx, fun h => ⟨g,h,rfl⟩⟩
  | succ k ih =>
    rw [stage_succ, stage_succ]
    constructor
    · intro u x hx
      rw [← ih, map_mul, map_mul, map_inv]
      exact u _ ⟨x,hx,rfl⟩
    · rintro u _ ⟨x,hx,rfl⟩
      simpa only [map_mul,map_inv] using (ih.mpr (u x hx))

end PauliPeriod
