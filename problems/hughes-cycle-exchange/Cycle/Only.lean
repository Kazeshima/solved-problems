import Cycle.Direct

/-!
# Two free turns in the entire path

With only two free turns, a lower-cost competitor must remove both and
leave every other turn alone. In particular there can be no mass change
on reversing all tags between those two cuts.
-/

namespace Hughes.Cycle

variable {n i j k x y z : Nat} {h p q : Path} {a b e : Bool} {E : Nat → Prop}

structure Only (n : Nat) (E : Nat → Prop) (h : Path) (x z : Nat) : Prop where
  lt : x < z
  le : z ≤ n
  ex : E x
  ez : E z
  bx : step h x = true
  bz : step h z = true
  all : ∀ i, i ≤ n → E i → step h i = true → i = x ∨ i = z

theorem cost_subset (hs : ∀ i, i < n → step h i = true → step p i = true) :
    cost h n ≤ cost p n ∧
    (cost p n ≤ cost h n → ∀ i, i < n → step h i = step p i) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => hs i (by omega))
    have hh := hs n (Nat.lt_succ_self _)
    have h₃ : bit (step h n) ≤ bit (step p n) := by
      cases he : step h n
      · simp
      rw [hh he]
      exact Nat.le_refl _
    rw [cost,cost]
    refine ⟨by omega,?_⟩
    intro ht i hi
    by_cases hlt : i < n
    · exact h₂ (by omega) i hlt
    obtain rfl : i = n := by omega
    have := show bit (step h i) = bit (step p i) by omega
    cases ha : step h i <;> cases hb : step p i <;> simp_all

theorem mass_of_steps (h0 : h 0 = p 0) (he : ∀ i, i ≤ n → step h i = step p i) :
    Balanced n h p := by
  have hh (i : Nat) (hi : i ≤ n) : h i = p i := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have := he i (by omega)
      unfold step at this
      rw [ih (by omega)] at this
      simpa using this
  have hs := mass_splice (h:=h) (p:=p) (Nat.zero_le n) (fun i _ hi => hh i hi) true
  simpa [mass] using hs

theorem Only.rigid (ho : Only n E h x z) (hp : Fits n E h p)
    (hc : turns n p < turns n h) : Balanced n (flip h x z) p := by
  have hs : ∀ i, i < n+1 → step (flip h x z) i = true → step p i = true := by
    intro i hi ht
    by_cases hx : i = x
    · subst i; rw [flip_step_left h ho.lt,ho.bx] at ht; contradiction
    by_cases hz : i = z
    · subst i; rw [flip_step_right h ho.lt,ho.bz] at ht; contradiction
    rw [flip_step_other h hx hz] at ht
    have hn : ¬ E i := by
      intro he
      rcases ho.all i (by omega) he ht with hv | hv <;> contradiction
    exact (hp.fixed i (by omega) hn).symm.trans ht
  have hb := flip_cost h ho.lt ho.le
  rw [ho.bx,ho.bz,bit_true] at hb
  have hh := hp.symm.ends.improve hc
  have hs' := (cost_subset hs).2 (show turns n p ≤ turns n (flip h x z) by omega)
  exact mass_of_steps (((flip_out h x z).ends ho.le).1.trans hp.ends.1)
    (fun i hi => hs' i (by omega))

theorem Only.minimum (ho : Only n E h x z) (hneq : gain h true x z ≠ 0) : Least n E h := by
  intro p hp hb
  by_cases he : turns n h ≤ turns n p
  · exact he
  have hv := ho.rigid hp (by omega)
  have := flip_mass h true (Nat.le_of_lt ho.lt) ho.le
  unfold Balanced at *
  omega

theorem Only.necessary (ho : Only n E h x z) (hl : Least n E h) :
    gain h true x z ≠ 0 := by
  intro he
  have hh := (Fits.refl h).flip_interval ho.lt ho.le ho.ex ho.ez
  have hb := flip_mass h true (Nat.le_of_lt ho.lt) ho.le
  have hc := hl _ hh (by unfold Balanced;omega)
  have := flip_cost h ho.lt ho.le
  rw [ho.bx,ho.bz,bit_true] at this
  omega

theorem Only.flat (ho : Only n E h x z) (hf : Flat h x z e) : Least n E h := by
  apply ho.minimum
  have hx := ho.lt
  cases e
  · have := Flat.gain_pos (e:=true) hf (Nat.le_of_lt hx)
    omega
  have := hf.gain_neg (Nat.le_of_lt hx)
  omega

end Hughes.Cycle
