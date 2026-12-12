import PauliPeriod.Parallel
import PauliPeriod.Jordan
import PauliPeriod.Constructions

/-! Any fixed period at least three, with no phase adjustment. -/

namespace PauliPeriod

noncomputable section

def adjusted (m r : ℕ) :=
  joinPerm (switch (f (m := m))) (jordan (2^r))

theorem adjusted_jump (m r : ℕ) (l : 2 ≤ r) :
    Jump (adjusted m r) (r+1) (1+height m+m+5) := by
  let F := f (m := m)
  have e : Translation (switch F ^ 2^(r+1)) := by
    have d : 8 ∣ 2^(r+1) := pow_dvd_pow 2 (show 3 ≤ r+1 by omega)
    obtain ⟨k,t⟩ := d
    rw [t,pow_mul,switch_eighth,one_pow]
    exact translation_one _
  have g : Translation (jordan (2^r) ^ 2^(r+1)) := by
    rw [jordan_order]
    exact translation_one _
  have p := period_join e g (fun h => jordan_nonconstant r h.2)
  have a := exact_switch (quad_f m)
  have b := (pure_clifford (p := jordan (2^r)) (jordan_aff _)).step
  have t := Flag.tri_select (lower_f m).long
  rw [show 1+height m+m+5 = 2+height m+m+1+3 by omega]
  exact jump_join a b t (jordan_tri _) p (1,0,0) (pipeline_nonconstant m)

set_option synthInstance.maxSize 8192 in
theorem fixed_any (m r : ℕ) (l : 2 ≤ r) :
    Witness (reprMon (Mon.pure (adjusted m r)))
      (24*m+10+2^r) (r+1) (1+height m+m+5) := by
  apply (adjusted_jump m r l).witness
  have c := (fixed_three m).dimension
  rw [Fintype.card_prod,c]
  have b : Fintype.card (Line (2^r)) = 2^(2^r+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card _]
  rw [b,← pow_add]
  congr 1
  omega

end
end PauliPeriod
