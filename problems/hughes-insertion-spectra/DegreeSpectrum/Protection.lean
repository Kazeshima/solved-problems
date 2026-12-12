import DegreeSpectrum.Packing

/-!
Protecting one gap vector in a fixed layer. Every other output on the
same layer can lose a block of m zeros and still exceed the target in
some coordinate. Such a predecessor cannot itself produce the target.
-/

namespace DegreeSpectrum

variable {m n t r : Nat} {xs ys cs us vs : List Nat}

theorem Raise.append (h : Raise n t xs ys) (g : Raise m r us vs) :
    Raise (n+m) (t+r) (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => simpa using g
  | cons a d _ ih =>
    simpa only [List.cons_append, Nat.add_assoc] using Raise.cons a d ih

/-- Some coordinate of the first list exceeds its counterpart. -/
inductive Over : List Nat → List Nat → Prop
  | here {a b : Nat} {xs ys} (h : b < a) : Over (a :: xs) (b :: ys)
  | later {a b : Nat} {xs ys} (h : Over xs ys) : Over (a :: xs) (b :: ys)

theorem Raise.not_over (h : Raise n t xs ys) : ¬ Over xs ys := by
  induction h with
  | nil => intro e; cases e
  | cons a d _ ih =>
    intro e
    cases e with
    | here h => omega
    | later h => exact ih h

theorem over_after {p s : List Nat} (hl : p.length = s.length) (h : Over xs ys) :
    Over (p ++ xs) (s ++ ys) := by
  induction p generalizing s with
  | nil =>
    cases s with
    | nil => exact h
    | cons => simp at hl
  | cons a p ih =>
    cases s with
    | nil => simp at hl
    | cons b s => exact .later (ih (Nat.succ.inj hl))

private theorem Over.split_at (h : Over xs ys) :
    ∃ p a q s b t, xs = p ++ a :: q ∧ ys = s ++ b :: t ∧
      p.length = s.length ∧ b < a := by
  induction h with
  | here h => exact ⟨[], _, _, [], _, _, rfl, rfl, rfl, h⟩
  | @later a b xs ys _ ih =>
    obtain ⟨p, x, q, s, y, t, rfl, rfl, hl, hlt⟩ := ih
    exact ⟨a :: p, x, q, b :: s, y, t, rfl, rfl, congrArg Nat.succ hl, hlt⟩

private theorem eq_of_not_over (hl : xs.length = ys.length) (h : ¬ Over xs ys) :
    xs.sum ≤ ys.sum ∧ (xs.sum = ys.sum → xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hn : ¬ y < x := fun hy => h (.here hy)
      obtain ⟨hs, he⟩ := ih (Nat.succ.inj hl) (fun ho => h (.later ho))
      simp only [List.sum_cons]
      refine ⟨by omega, fun hsum => ?_⟩
      rw [show x = y by omega, he (by omega)]

private theorem sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, Nat.add_assoc]

private theorem sum_deficit (hl : xs.length = ys.length)
    (hx : ∀ a ∈ xs, a < m) (hy : ∀ b ∈ ys, m ≤ b) :
    xs.sum + xs.length ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have ha := hx a List.mem_cons_self
      have hb := hy b List.mem_cons_self
      have ht := ih (Nat.succ.inj hl) (fun _ h => hx _ (List.mem_cons_of_mem _ h))
        (fun _ h => hy _ (List.mem_cons_of_mem _ h))
      simp only [List.sum_cons, List.length_cons]
      omega

/-- The deletion lemma. If possible, remove the block outside a chosen
excess coordinate. Otherwise each of the other coordinates has a deficit
of at least one, so the chosen coordinate has excess strictly above m. -/
theorem protect (hm : 0 < m) (hl : ys.length = cs.length) (hs : ys.sum = cs.sum)
    (hd : m+2 ≤ cs.length) (hc : ∀ a ∈ cs, m ≤ a) (hne : ys ≠ cs) :
    ∃ xs, Raise m 1 xs ys ∧ Over xs cs := by
  have he : Over ys cs := by
    by_cases h : Over ys cs
    · exact h
    · exact False.elim (hne ((eq_of_not_over hl h).2 hs))
  obtain ⟨p, a, q, s, b, t, rfl, rfl, hp, hab⟩ := he.split_at
  by_cases hleft : ∃ i ∈ p, m ≤ i
  · obtain ⟨p', g⟩ := remove_block hm hleft
    exact ⟨p' ++ a :: q, by simpa using g.append (Raise.refl (a :: q)),
      over_after (g.length.symm.trans hp) (.here hab)⟩
  by_cases hright : ∃ i ∈ q, m ≤ i
  · obtain ⟨q', g⟩ := remove_block hm hright
    exact ⟨p ++ a :: q', by simpa using (Raise.refl p).append (g.preserve a),
      over_after hp (.here hab)⟩
  have hx : ∀ i ∈ p ++ q, i < m := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact Nat.lt_of_not_ge (fun h => hleft ⟨i, hi, h⟩)
    · exact Nat.lt_of_not_ge (fun h => hright ⟨i, hi, h⟩)
  have hy : ∀ i ∈ s ++ t, m ≤ i := by
    intro i hi
    apply hc
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append.mpr (.inl hi)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hi))
  simp only [List.length_append, List.length_cons, sum_append, List.sum_cons] at hl hs hd
  have hdef := sum_deficit (by simp only [List.length_append]; omega) hx hy
  simp only [List.length_append, sum_append] at hdef
  have hdel := remove_head a q hm (by omega)
  exact ⟨p ++ (a-m) :: q, by simpa using (Raise.refl p).append hdel,
    over_after hp (.here (by omega))⟩

/-- Every cost r in [1,m] can be programmed into a target with enough
large coordinates, by deleting positive amounts from the first r gaps. -/
theorem choose_predecessor (hr : 0 < r) (hrm : r ≤ m) (hl : r ≤ cs.length)
    (hc : ∀ a ∈ cs, m ≤ a) : ∃ xs, Raise m r xs cs := by
  induction r generalizing m cs with
  | zero => omega
  | succ r ih =>
    cases cs with
    | nil => simp at hl
    | cons a cs =>
      have ha := hc a List.mem_cons_self
      by_cases hz : r = 0
      · subst r
        exact ⟨_, remove_head a cs hrm ha⟩
      cases m with
      | zero => omega
      | succ m =>
        have ht : ∀ b ∈ cs, m ≤ b := by
          intro b hb
          have := hc b (List.mem_cons_of_mem _ hb)
          omega
        obtain ⟨xs, g⟩ := ih (by omega) (Nat.le_of_succ_le_succ hrm)
          (Nat.le_of_succ_le_succ hl) ht
        have ha' : a - 1 + 1 = a := by omega
        exact ⟨(a-1) :: xs, by
          simpa [charge, ha', Nat.add_comm 1] using Raise.cons (a-1) 1 g⟩

end DegreeSpectrum
