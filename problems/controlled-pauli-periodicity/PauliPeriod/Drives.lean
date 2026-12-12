import PauliPeriod.Schedule

/-! The same wiring can be driven by two or four time differences.
The initial vector and the time offset are arbitrary. -/

namespace PauliPeriod

variable {m r δ : ℕ}

def Drives (r δ : ℕ) (x : ℕ → Reg m) : Prop :=
  ∀ i, diff^[2^r] (fun t => x t i) = fun t => f (x (t+δ)) i

namespace Drives
variable {x : ℕ → Reg m} (h : Drives r δ x)
include h

theorem z_degree (j : ℕ) (l : j ≤ m) :
    Lead (fun t => z (x t) j) (2^r*j) := by
  induction j with
  | zero =>
    simp only [z_zero, mul_zero]
    exact Lead.flat
  | succ j ih =>
    rw [Nat.mul_succ]
    apply ((ih (by omega)).shift δ).integrate
    simp only [z_succ (l := show j < m from l)]
    exact h (.inl ⟨j,l⟩)

theorem power_step (j : ℕ) (l : j ≤ m)
    (w : Lead (fun t => a (x t) j) (2^r*slope m j)) :
    Lead (fun t => x t (.inr (.inl ⟨j,by omega⟩))) (2^r*summit m j) := by
  have g := h.z_degree (m-j) (by omega)
  have e := Lead.complement _ _ w g (slope_pair l)
  rw [← slope_pair l, Nat.mul_succ, Nat.mul_add]
  exact (e.shift δ).integrate _ (h (.inr (.inl ⟨j,by omega⟩)))

theorem a_degree (j : ℕ) (l : j ≤ m) :
    Lead (fun t => a (x t) j) (2^r*slope m j) := by
  induction j with
  | zero =>
    simp only [a_zero]
    exact h.z_degree _ (start_le m)
  | succ j ih =>
    have le : j ≤ m := by omega
    have u := ih le
    have p := h.power_step j le u
    have v := Nat.mul_lt_mul_of_pos_left (slope_lt le) (show 0 < 2^r by positivity)
    rw [slope_succ le, Nat.mul_succ, Nat.mul_add]
    simp only [summit, ← pow_add] at p v ⊢
    apply ((p.top_mul u v).shift δ).integrate
    simp only [a_succ (l := show j < m from l)]
    exact h (.inr (.inr ⟨j,l⟩))

theorem p_degree (i : Fin (m+1)) :
    Lead (fun t => x t (.inr (.inl i))) (2^r*summit m i.val) :=
  h.power_step i.val (by omega) (h.a_degree i.val (by omega))

theorem last_degree :
    Lead (fun t => x t (.inr (.inl (Fin.last m)))) (2^(r+height m+m)) := by
  have e := h.p_degree (Fin.last m)
  simpa only [Fin.val_last, summit, ← pow_add, Nat.add_assoc] using e

end Drives
end PauliPeriod
