import LastEntry.Tables

/-!
The algebraic argument needs four combinatorial identities. We prove
these separately, so the change of transfer matrices can be read
independently of the encodings of the objects.
-/

namespace LastEntry
open PoweredCatalan

structure Rules (b y : ℤ) (Q : Series) (G : ℤ → Series) : Prop where
  cuts : ∀ {M a}, Alphabet M a → ∀ t z u,
    (Q ⋄ table b z y u) t a = table b z y (phi b u) t a
  total : ∀ {M a t}, Alphabet M a → above t a → ∀ z,
    G z t a + unitS t a = closedTable b z y t a
  opening : ∀ {M a t}, Alphabet M a → above t a →
    y * G 1 t a + unitS t a = Q t a
  split : ∀ {M a t x}, Alphabet M (x::a) → x ≤ t → ∀ z,
    G z t (x::a) = z*y * (G 1 ⋄ closedTable b z y) t a

theorem conv_sub (f g h : Series) : (f-g) ⋄ h = f ⋄ h - g ⋄ h := by
  apply eq_sub_iff_add_eq.mpr
  rw [← add_conv,sub_add_cancel]

theorem conv_sub' (f g h : Series) : f ⋄ (g-h) = f ⋄ g - f ⋄ h := by
  apply eq_sub_iff_add_eq.mpr
  rw [← conv_add,sub_add_cancel]

variable {b y : ℤ} {Q : Series} {G : ℤ → Series} {M t x : ℕ} {a : Word}

theorem above.sub (h : above t a) {p : Word} (hp : p.Sublist a) :
    above t p := fun i hi => h i (hp.subset hi)

theorem above.cons (ha : Alphabet M (x::a)) (h : t < x) : above t (x::a) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|e
  · exact h
  · exact lt_trans h (ha.cons.2.1 i e)

theorem put_table (ha : Alphabet M a) (hx : x ≤ t)
    (b z y : ℤ) (u : Col) (f : Series) :
    (f ⋄ put x (table b z y u)) t a = (f ⋄ table b z y (slow b z u)) t a :=
  conv_right ha.nodup (fun _ hu p _ => table_put _ _ _ _ (le_trans hx hu) p) _

namespace Rules
variable (h : Rules b y Q G)
include h

theorem total_conv (ha : Alphabet M a) (hg : above t a)
    (z : ℤ) (f : Series) :
    (closedTable b z y ⋄ f) t a = (G z ⋄ f) t a + f t a := by
  have he : (closedTable b z y ⋄ f) t a = ((G z + unitS) ⋄ f) t a :=
    conv_left ha.nodup (fun _ hs => (h.total (ha.sub hs) (hg.sub hs) z).symm) f
  rw [he,add_conv,unit_conv]; rfl

theorem opening_conv (ha : Alphabet M a) (hg : above t a)
    (z : ℤ) (u : Col) :
    y * (G 1 ⋄ table b z y u) t a =
      table b z y (phi b u) t a - table b z y u t a := by
  have he : (Q ⋄ table b z y u) t a = ((y • G 1 + unitS) ⋄ table b z y u) t a :=
    conv_left ha.nodup (fun _ hs => (h.opening (ha.sub hs) (hg.sub hs)).symm) _
  rw [h.cuts ha,add_conv,scale_conv,unit_conv] at he
  rw [he]; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_right]

theorem put_closed (ha : Alphabet M a) (hx : x ≤ t) :
    closedTable b 1 y t (x::a) = (Q ⋄ closedTable b 1 y) t a := by
  rw [closedTable,h.cuts ha,table_put _ _ _ _ hx]
  have he : slow b 1 (basis 0) = phi b (basis 0) := by
    rw [slow,LinearMap.comp_apply,diag_basis,mu_zero,one_smul]
  rw [he]

theorem base_shift (ha : Alphabet M a) (hg : above t a)
    (z : ℤ) (u : Col) :
    y * (closedTable b 1 y ⋄ table b z y u) t a +
        table b z y (shift (slow b z u)) t a =
      up (table b z y (shift u)) t a := by
  rw [h.total_conv ha hg,mul_add,h.opening_conv ha hg,up_above _ _ _ _ hg,
    fast_shift,map_add,map_add,map_sub,map_smul]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Rules
end LastEntry
