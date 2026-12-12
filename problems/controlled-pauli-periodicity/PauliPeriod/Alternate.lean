import PauliPeriod.Selector

/-! The two-step dynamics of the switched array.
Four forward differences of its active X-bank give precisely the old update. -/

namespace PauliPeriod

variable {m : ℕ}

def active (a b : Bank (Reg m)) (t : ℕ) : Reg m :=
  (orbit (wiring f) 1 a b t).1.1

theorem pipeline (a b : Bank (Reg m)) : Drives 2 2 (active a b) := by
  intro i
  let o := orbit (wiring f) 1 a b
  let X := fun t => (o t).1.1 i
  let Z := fun t => (o t).2.2.2.2 i
  let S := fun t => (o t).1.2.2.1 i
  let Y := fun t => (o t).2.2.1 i
  have x : diff X = Z := by
    funext t
    simp only [diff, X, Z, o, left_step, wiring, cancel, add_zero, one_smul,
      Prod.fst_add, Pi.add_apply]
    rw [add_right_comm, cancel, zero_add]
  have z : diff Z = fun t => S (t+1) := by
    funext t
    simp only [diff, Z, S, o, right_step, wiring, one_smul, Prod.snd_add, Pi.add_apply]
    rw [add_right_comm, cancel, zero_add]
  have s : diff (fun t => S (t+1)) = fun t => Y (t+1) := by
    funext t
    rw [diff]
    change (orbit (wiring f) 1 a b (t+1+1)).1.2.2.1 i + _ = _
    rw [left_step]
    simp only [wiring, S, Y, o, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [add_right_comm, cancel, zero_add]
  have y : diff (fun t => Y (t+1)) = fun t => f (active a b (t+2)) i := by
    funext t
    rw [diff]
    change (orbit (wiring f) 1 a b (t+1+1)).2.2.1 i + _ = _
    rw [right_step]
    simp only [wiring, Y, o, active, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [add_right_comm, cancel, zero_add]
  change diff (diff (diff (diff X))) = _
  rw [x,z,s,y]

theorem inactive (a b : Bank (Reg m)) (t : ℕ) :
    (orbit (wiring f) 0 a b t).1.1 = a.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [left_step, Prod.fst_add, ih]
    simp [wiring]

theorem pipeline_nonconstant (m : ℕ) :
    ¬ ∃ d, ∀ x : Box (Reg m),
      (alternate (wiring f) ^ (2^(2+height m+m+1))) x = x + d := by
  rintro ⟨d,h⟩
  have e (c : Bit) := congrArg (fun p => p.2.1.1) (h (c,0,0))
  simp only [pow_succ', pow_mul, alt_pow, Prod.fst_add, Prod.snd_add, zero_add] at e
  have l := inactive (0 : Bank (Reg m)) 0 (clock m 2)
  have r := (pipeline (0 : Bank (Reg m)) 0).moves 0
  simp only [zero_add, active, orbit_zero, Prod.fst_zero] at r
  exact tick_ne m (r.symm.trans (((e 1).trans (e 0).symm).trans l))

end PauliPeriod
