import LastEntry.Propagation

/-! Apply the product of the boundary factors to the successive
extensions of the alphabet by fresh largest letters. -/

namespace LastEntry
open PoweredCatalan

def pad (t : ℕ) (a : Word) : ℕ → Word
  | 0 => a
  | j+1 => pad t a j ++ [ceiling t (pad t a j)]

def band (b z y : ℤ) (g : Series) (i t : ℕ) (a : Word) : Col :=
  fun j => z*y * mix b z y g i t (pad t a j)

def value (b z y : ℤ) (g : Series) (i : ℕ) : Series :=
  fun t a => twist b z i (band b z y g i t a) 0

def goal (b z y : ℤ) (i : ℕ) : Series :=
  fun t a => y^(i+1) * power (quiet z y) (lowN t a)
    (power (fast b z y) (highN t a) (basis 0)) (i+1)

variable {a : Word} {M t x : ℕ} (j i : ℕ)

theorem pad_cons (hx : x ≤ t) (a : Word) :
    pad t (x::a) j = x :: pad t a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pad,ih,pad,List.cons_append,ceiling,extreme hx]; rfl

theorem pad_above (ha : above t a) : above t (pad t a j) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    intro x hx
    rw [pad] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ih x hx
    · rw [List.mem_singleton.mp hx]; exact below _ _

theorem pad_alphabet (ha : Alphabet M a) (t : ℕ) :
    ∃ n, Alphabet n (pad t a j) := by
  induction j with
  | zero => exact ⟨_,ha⟩
  | succ j ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,expand h t⟩

theorem pad_length (t : ℕ) (a : Word) :
    (pad t a j).length = a.length + j := by
  induction j <;> simp_all [pad,Nat.add_assoc]

theorem twist_offset (a : Word) (b z : ℤ) (u : Col) :
    twist b z i (fun j => u (a.length + j)) =
      fun j => twist b z i u (a.length + j) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [twist_succ,twist_succ]
    exact ih (factor (coeff b z i) u)

theorem goal_low (hx : x ≤ t) (a : Word) (b z y : ℤ) :
    goal b z y i t (x::a) = mu z i * goal b z y i t a +
      goal b z y (i+1) t a := by
  unfold goal
  rw [(low_cons hx a).1,(low_cons hx a).2,power_next,quiet_apply,sh_succ,
    pow_succ y (i+1)]
  ring

variable {b y : ℤ} {Q : Series} {G : ℤ → Series}

namespace Rules
variable (h : Rules b y Q G)
include h

theorem value_above (ha : Alphabet M a) (hg : above t a) (z : ℤ) (i : ℕ) :
    value b z y (G 1) i t a = goal b z y i t a := by
  have he : band b z y (G 1) i t a =
      fun j => ((z*b) • q b z y (i+1)) (a.length + j) := by
    funext j
    obtain ⟨_,hp⟩ := pad_alphabet j ha t
    rw [band,h.mix_above hp (pad_above j hg),pad_length]
    rfl
  rw [value,he,twist_offset,change_row,goal,(no_low hg).1,(no_low hg).2,power_zero]
  rfl

theorem band_low (ha : Alphabet M (x::a)) (hx : x ≤ t) (z : ℤ) (i : ℕ) :
    band b z y (G 1) i t (x::a) = mu z i • band b z y (G 1) i t a +
      factor (coeff b z i) (band b z y (G 1) (i+1) t a) := by
  funext j
  obtain ⟨_,hp⟩ := pad_alphabet j ha t
  rw [pad_cons j hx] at hp
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,factor_apply,band,pad_cons j hx,
    h.mix_low hp hx,up]
  rw [show pad t a (j+1) = pad t a j ++ [ceiling t (pad t a j)] from rfl]
  ring

theorem value_low (ha : Alphabet M (x::a)) (hx : x ≤ t) (z : ℤ) (i : ℕ) :
    value b z y (G 1) i t (x::a) = mu z i * value b z y (G 1) i t a +
      value b z y (G 1) (i+1) t a := by
  rw [value,h.band_low ha hx,map_add,map_smul,← twist_succ]; rfl

theorem value_goal (ha : Alphabet M a) (t : ℕ) (z : ℤ) (i : ℕ) :
    value b z y (G 1) i t a = goal b z y i t a := by
  induction a generalizing i with
  | nil => exact h.value_above ha (by simp [above]) z i
  | cons x a ih =>
    by_cases hx : x ≤ t
    · rw [h.value_low ha hx,goal_low i hx,ih ha.cons.2.2,ih ha.cons.2.2]
    · exact h.value_above ha (above.cons ha (lt_of_not_ge hx)) z i

theorem answer (ha : Alphabet M a) (t : ℕ) (z : ℤ) :
    G z t a + unitS t a = wanted b z y t a := by
  by_cases hg : above t a
  · rw [h.total ha hg,closedTable,table_above _ _ _ _ hg,wanted,
      (no_low hg).1,(no_low hg).2,power_zero]
  cases a with
  | nil => exact (hg (by simp [above])).elim
  | cons x a =>
    have hx : x ≤ t := le_of_not_gt (fun he => hg (above.cons ha he))
    have hh := h.value_goal ha.cons.2.2 t z 0
    rw [h.split ha hx,unitS,if_neg (List.cons_ne_nil _ _),add_zero]
    change value b z y (G 1) 0 t a = _
    rw [hh,goal,wanted,(low_cons hx a).1,(low_cons hx a).2,
      power_next,quiet_apply,sh_zero,zero_mul,add_zero,pow_one]

end Rules
end LastEntry
