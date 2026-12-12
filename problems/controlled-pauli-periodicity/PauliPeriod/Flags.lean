import PauliPeriod.Pauli
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Positivity

/-! A coordinate flag may have redundant coordinates or ties.
The strict dependence on lower coordinates forces a finite 2-group.
Nilpotence converts this into a hierarchy-membership certificate. -/

namespace PauliPeriod

variable {V ι : Type} [AddCommGroup V]

structure Flag (V ι : Type) [AddCommGroup V] where
  size : ℕ
  rank : ι → ℕ
  bound : ∀ i, rank i < size
  bit : ι → V → Bit
  add : ∀ i x y, bit i (x+y) = bit i x + bit i y
  sep : ∀ x y, (∀ i, bit i x = bit i y) → x = y

namespace Flag

def Agree (D : Flag V ι) (n : ℕ) (x y : V) :=
  ∀ i, D.rank i < n → D.bit i x = D.bit i y

def Lower (D : Flag V ι) (F : V → V) :=
  ∀ i x y, D.Agree (D.rank i) x y → D.bit i (F x) = D.bit i (F y)

def Tri (D : Flag V ι) (p : Equiv.Perm V) :=
  ∀ i x y, D.Agree (D.rank i) x y →
    D.bit i (p x) + D.bit i x = D.bit i (p y) + D.bit i y

variable {D : Flag V ι} {n m : ℕ} {x y : V} {p q : Equiv.Perm V}

theorem Agree.mono (h : D.Agree n x y) (l : m ≤ n) : D.Agree m x y :=
  fun i v => h i (v.trans_le l)

theorem Tri.preserve (t : D.Tri p) (e : D.Agree n x y) : D.Agree n (p x) (p y) := by
  intro i l
  have g := t i x y (e.mono l.le)
  rw [e i l] at g
  exact add_right_cancel g

theorem tri_one (D : Flag V ι) : D.Tri 1 := by
  intro i x y _
  simp

theorem Tri.mul (a : D.Tri p) (b : D.Tri q) : D.Tri (p*q) := by
  intro i x y e
  have u := a i (q x) (q y) (b.preserve e)
  have w := congrArg₂ (· + ·) u (b i x y e)
  simpa only [Equiv.Perm.mul_apply, ← add_assoc, cancel₂] using w

theorem Tri.pow (a : D.Tri p) (n : ℕ) : D.Tri (p^n) := by
  induction n with
  | zero => exact tri_one _
  | succ n ih => rw [pow_succ]; exact ih.mul a

theorem Tri.closed (a : D.Tri p) (n : ℕ) (x : V) :
    D.Agree n ((p^(2^n)) x) x := by
  induction n with
  | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    intro i l
    have e := a.pow (2^n) i _ _ (ih.mono (Nat.le_of_lt_succ l))
    rw [add_comm _ (D.bit i x)] at e
    rw [pow_succ,pow_mul,sq,Equiv.Perm.mul_apply]
    exact add_right_cancel e

theorem Tri.power (a : D.Tri p) : p^(2^D.size) = 1 := by
  ext x : 1
  exact D.sep _ x (fun i => a.closed _ x i (D.bound i))

theorem Tri.inv (a : D.Tri p) : D.Tri p⁻¹ := by
  have u : 0 < 2^D.size := by positivity
  have e : p⁻¹ = p^(2^D.size-1) := by
    apply mul_right_cancel (b := p)
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel u, a.power]
  rw [e]
  exact a.pow _

def group (D : Flag V ι) : Subgroup (Mon V) where
  carrier := {a | D.Tri a.p}
  one_mem' := tri_one _
  mul_mem' := fun {_ _} a b => Tri.mul a b
  inv_mem' := fun {_} a => Tri.inv a

theorem contains (D : Flag V ι) : pauli V ≤ D.group := by
  rintro a ⟨⟨v,hv⟩,_⟩
  change D.Tri a.p
  intro i x y _
  rw [hv,hv,D.add,D.add,add_right_comm,cancel,zero_add,add_right_comm,cancel,zero_add]

theorem two_group (D : Flag V ι) : IsPGroup 2 D.group := by
  intro a
  refine ⟨D.size+2,Subtype.ext ?_⟩
  change (a.val)^(2^(D.size+2)) = 1
  rw [pow_add,pow_mul]
  apply Mon.phase_four
  rw [Mon.pow_p]
  exact Tri.power a.property

end Flag

theorem stage_from_center {G : Type} [Group G] {P H : Subgroup G} (e : P ≤ H)
    {k : ℕ} {g : H} (h : g ∈ upperCentralSeries H k) : Stage P k g.val := by
  induction k generalizing g with
  | zero =>
    rw [upperCentralSeries_zero, Subgroup.mem_bot] at h
    subst g
    exact P.one_mem
  | succ k ih =>
    rw [stage_bracket]
    intro x hx
    exact ih ((mem_upperCentralSeries_succ_iff.mp h) ⟨x,e hx⟩)

theorem Flag.Tri.member [Finite V] {D : Flag V ι} {p : Equiv.Perm V} (t : D.Tri p) :
    ∃ k, Level (pauli _) k (Mon.pure p) := by
  obtain ⟨n,h⟩ := D.two_group.isNilpotent.nilpotent'
  refine ⟨n+1,level_succ.mpr (stage_from_center D.contains
    (g := ⟨Mon.pure p,t⟩) (k := n) ?_)⟩
  rw [h]
  exact Subgroup.mem_top _

end PauliPeriod
