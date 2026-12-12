import LastEntry.Kernel

/-!
Convolving the unknown last-letter distribution with all the terminal
columns produces a system in which only adjacent widths interact.
-/

namespace LastEntry
open PoweredCatalan

def mix (b z y : ℤ) (g : Series) (i : ℕ) := g ⋄ table b z y (basis i)

variable {b y : ℤ} {Q : Series} {G : ℤ → Series} {M t x : ℕ} {a : Word}

namespace Rules
variable (h : Rules b y Q G)
include h

theorem mix_above (ha : Alphabet M a) (hg : above t a) (z : ℤ) (i : ℕ) :
    z*y * mix b z y (G 1) i t a = z*b * q b z y (i+1) a.length := by
  have he : phi b (basis i) = basis i + b • tailCol (i+1) := by
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp [phi_apply,basis,tailCol,Nat.succ_le_iff]
  rw [mix,mul_assoc,h.opening_conv ha hg,he,map_add,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [table_above _ _ _ _ hg,q_def]
  ring

theorem with_closed (ha : Alphabet M a) (t : ℕ) (z : ℤ) (u : Col) :
    (y • (closedTable b 1 y ⋄ table b z y u) + table b z y (slow b z u)) t a =
    (table b z y (slow b z u - shift (slow b z u)) +
      up (table b z y (shift u))) t a := by
  rw [map_sub]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [← h.transfer ha]; ring

theorem mix_low (ha : Alphabet M (x::a)) (hx : x ≤ t) (z : ℤ) (i : ℕ) :
    mix b z y (G 1) i t (x::a) = mu z i * mix b z y (G 1) i t a +
      (up (mix b z y (G 1) (i+1)) t a +
       coeff b z i * mix b z y (G 1) (i+1) t a) := by
  have ht := ha.cons.2.2
  let f := table b z y (basis i)
  have he : (put x (G 1) ⋄ f) t a = ((y • (G 1 ⋄ closedTable b 1 y)) ⋄ f) t a := by
    apply conv_left ht.nodup
    intro p hp
    have hh := h.split (ha.sub (.cons₂ x hp)) hx 1
    rw [one_mul] at hh
    exact hh
  have hw :
      (G 1 ⋄ (y • (closedTable b 1 y ⋄ f) + table b z y (slow b z (basis i)))) t a =
      (G 1 ⋄ (table b z y (slow b z (basis i) - shift (slow b z (basis i))) +
        up (table b z y (shift (basis i))))) t a :=
    conv_right ht.nodup (fun v _ _ hp => h.with_closed (ht.sub hp) v z _) _
  rw [conv_add,conv_scale,Pi.add_apply,Pi.add_apply] at hw
  rw [conv_add,Pi.add_apply,Pi.add_apply,
     conv_up ht.nodup t _ _ (fun _ _ hg => empty_shift b z y (basis i) hg),
     diff_slow,diag_basis,map_smul,sh_basis,map_add,map_smul,map_smul,map_smul,
     conv_add,conv_scale,conv_scale,conv_scale] at hw
  unfold mix
  rw [leibniz hx,put_table ht hx]
  change (put x (G 1) ⋄ f) t a + _ = _
  rw [he,scale_conv,Pi.smul_apply,Pi.smul_apply,conv_assoc ht.nodup]
  rw [Pi.smul_apply,Pi.smul_apply] at hw
  rw [hw]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coeff]
  ring

end Rules
end LastEntry
