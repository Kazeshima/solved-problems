import Rhombus.CoronaRecurrence
import Rhombus.Quasi

/-!
# A simultaneous recurrence for every symmetry-reduced column

The characteristic polynomial is (E−4)^5 (E−2)^6 (E+2)^3 (E²−2)^3.
The product of two third-order factors is (E²−4)^3 on the parity part.
-/

namespace Rhombus.Corona
noncomputable section

private def inside (f : ℕ → ℚ) : ℕ → ℚ :=
  difference (-2) 3 (difference 4 5 (difference 2 6 f))

def orbitAnnihilator (f : ℕ → ℚ) : ℕ → ℚ := jump 2 (inside f)

private theorem inner_linear (f g h : ℕ → ℚ) :
    inside (f-g+h) = inside f - inside g + inside h := by
  simp only [inside,difference_linear]

private theorem scale (r : ℚ) (d : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    difference r d (fun m => 4 * f m) n = 4 * difference r d f n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [difference,step,ih]
    ring

private theorem inner_scale (f : ℕ → ℚ) :
    inside (fun n => 4*f n) = fun n => 4*inside f n := by
  have he (r : ℚ) (d : ℕ) (g : ℕ → ℚ) :
      difference r d (fun n => 4*g n) = fun n => 4*difference r d g n :=
    funext (scale r d g)
  unfold inside
  rw [he,he,he]

private theorem jump_commute (r s : ℚ) (d : ℕ) (f : ℕ → ℚ) :
    jump r (difference s d f) = difference s d (jump r f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [difference,difference,← ih]
    funext n
    unfold jump step
    ring

private theorem jump_factor (f : ℕ → ℚ) :
    difference (-2) 3 (difference 2 3 f) = jump 4 f := by
  funext n
  simp only [difference,step,jump]
  ring

private theorem inner_congr {f g : ℕ → ℚ} (n : ℕ) (h : ∀ m ≥ n, f m = g m) :
    inside f n = inside g n := by
  apply tail_congr
  intro i hi
  apply tail_congr
  intro j hj
  apply tail_congr
  intro m hm
  exact h m (by omega)

private theorem inner_middle (n k : ℕ) (hn : k ≤ n) : inside (middle k) n = 0 := by
  unfold inside
  have h (f : ℕ → ℚ) : difference 2 6 f = difference 2 3 (difference 2 3 f) := rfl
  rw [commute (-2) 4, h, commute (-2) 2 3 3, jump_factor]
  have hz : difference 4 5 (difference 2 3 (jump 4 (middle k))) n =
      difference 4 5 (difference 2 3 0) n := by
    apply tail_congr
    intro m hm
    apply tail_congr
    intro j hj
    exact jump_middle j k (by omega)
  rw [hz,difference_zero,difference_zero,Pi.zero_apply]

private theorem bottom_zero (n k : ℕ) (hn : k ≤ n) : orbitAnnihilator (bottom k) n = 0 := by
  have he : orbitAnnihilator (bottom k) = inside (jump 2 (bottom k)) := by
    simp only [orbitAnnihilator,inside,jump_commute]
  rw [he,inner_congr (g := 0) n (fun m hm => jump_bottom m k (by omega))]
  simp only [inside,difference_zero,Pi.zero_apply]

private theorem large_zero (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    inside (fun m => total m k - ((m:ℚ)-2)) n = 0 := by
  let f : ℕ → ℚ := fun m => 4^m * quartic k m
  let g : ℕ → ℚ := fun m => 2^m * quintic k m
  have he : ∀ m ≥ n, total m k - ((m:ℚ)-2) = (f-g+0) m := by
    intro m hm
    simp only [total_formula m k hk (by omega), add_sub_cancel_right,
      f,g,quartic,quintic,add_zero,Pi.sub_apply]
  have hf : difference 4 5 f = 0 := quartic_zero k
  have hg : difference 2 6 g = 0 := quintic_zero k
  rw [inner_congr n he,inner_linear]
  unfold inside
  rw [commute 4 2, hf, hg]
  simp only [difference_zero,sub_zero,add_zero,Pi.zero_apply]

/-- Every nonsquare tail of the reduced corona array satisfies the order-20 recurrence. -/
theorem orbit_recurrence (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    orbitAnnihilator (fun m => (orbits m k : ℚ)) n = 0 := by
  let f : ℕ → ℚ := fun m => (orbits m k : ℚ)
  let g : ℕ → ℚ := fun m => total m k - ((m:ℚ)-2)
  have he : ∀ m ≥ n, (fun i => 4 * f i) m = (middle k - bottom k + g) m :=
    fun m hm => split_orbits m k hk (by omega)
  have ha (m : ℕ) (hm : n ≤ m) : 4 * inside f m = -(inside (bottom k) m) := by
    rw [← show inside (fun i => 4 * f i) m = 4 * inside f m by rw [inner_scale],
      inner_congr (g := middle k - bottom k + g) m (fun j hj => he j (by omega)),
      inner_linear,Pi.add_apply,Pi.sub_apply,inner_middle m k (by omega)]
    have hg : inside g m = 0 := large_zero m k hk (by omega)
    rw [hg,add_zero,zero_sub]
  have hz := bottom_zero n k (by omega)
  change orbitAnnihilator f n = 0
  unfold orbitAnnihilator jump at hz ⊢
  linarith only [ha n le_rfl,ha (n+2) (by omega),ha (n+4) (by omega),ha (n+6) (by omega),hz]

end
end Rhombus.Corona
