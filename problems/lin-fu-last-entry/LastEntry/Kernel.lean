import LastEntry.Interface

/-! The transfer identity, by induction on the alphabet. It removes
a product of two history sums without any division of weights. -/

namespace LastEntry
open PoweredCatalan

variable {b y : ℤ} {Q : Series} {G : ℤ → Series} {M t x : ℕ} {a : Word}

namespace Rules
variable (h : Rules b y Q G)
include h

theorem put_product (ha : Alphabet M a) (hx : x ≤ t) (z : ℤ) (u : Col) :
    (closedTable b 1 y ⋄ table b z y u) t (x::a) =
      (Q ⋄ closedTable b 1 y ⋄ table b z y u) t a +
      (closedTable b 1 y ⋄ table b z y (slow b z u)) t a := by
  rw [leibniz hx,put_table ha hx,← conv_assoc ha.nodup]
  refine congrArg (· + _) (conv_left ha.nodup ?_ _)
  intro p hp
  exact h.put_closed (ha.sub hp) hx

theorem transfer (ha : Alphabet M a) (t : ℕ) (z : ℤ) (u : Col) :
    y * (closedTable b 1 y ⋄ table b z y u) t a +
        table b z y (shift (slow b z u)) t a =
      up (table b z y (shift u)) t a := by
  induction a using (measure List.length).wf.induction generalizing t u with
  | h a ih =>
    cases a with
    | nil => exact h.base_shift ha (by simp [above]) z u
    | cons x a =>
      by_cases hx : x ≤ t
      · have ht := ha.cons.2.2
        have he : (Q ⋄ (y • (closedTable b 1 y ⋄ table b z y u) +
            table b z y (shift (slow b z u)))) t a =
            (Q ⋄ up (table b z y (shift u))) t a := by
          apply conv_right ht.nodup
          intro v _ p hp
          exact ih p (Nat.lt_succ_of_le hp.length_le) (ht.sub hp) v u
        rw [conv_add,conv_scale,Pi.add_apply,Pi.add_apply,h.cuts ht,conv_up ht.nodup t _ _
          (fun _ _ hg => empty_shift b z y u hg),up,h.cuts (expand ht t)] at he
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
        have hs := ih a (Nat.lt_succ_self _) ht t (slow b z u)
        rw [h.put_product ht hx,table_put _ _ _ _ hx,slow_shift,map_add,
          up_cons hx,up,put,table_put _ _ _ _ hx,slow_shift,map_add]
        simp only [Pi.add_apply,up] at hs ⊢
        linear_combination he + hs
      · exact h.base_shift ha (above.cons ha (lt_of_not_ge hx)) z u

end Rules
end LastEntry
