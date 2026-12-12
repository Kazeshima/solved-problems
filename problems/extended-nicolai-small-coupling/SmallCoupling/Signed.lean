import SmallCoupling.Realize

/-! Initial profile and the resulting character of a periodic chain. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule

open Fracton

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem at_zero :
    data (twin (-1) (LinearMap.id : End ℂ V)) create create =
      Data.scale (finrank ℂ V) Data.init := by
  let G := twin (-1) (LinearMap.id : End ℂ V)
  let a := (create : End ℂ (V × V))
  let j := LinearMap.inr ℂ V V
  have he : LinearMap.range a = LinearMap.ker a := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨u,h⟩
      rw [← h]
      rfl
    · intro h
      have hx : x = 0 := (Prod.mk.inj (mem_ker.mp h)).2
      exact ⟨(y,0),Prod.ext hx.symm rfl⟩
  have hj : LinearMap.range a = LinearMap.range j := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.1,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨(y,0),rfl⟩
  have h : Homog LinearMap.id G j (-1) := by intro x; simp [G,twin,j]
  have x : chi G (LinearMap.range a) = -(finrank ℂ V : ℂ) := by
    rw [hj,h.chi_range (by norm_num),ker_eq_bot.mpr LinearMap.inr_injective,
      chi_bot,trace_id]
    ring
  have y : trace ℂ _ G = 0 := by
    unfold G
    rw [twin,trace_prodMap',map_smul,smul_eq_mul]
    ring
  have hb : a.comp a = 0 := LinearMap.ext (fun _ => rfl)
  change data G a a = _
  simp [data,Data.scale,Data.init,hb,← he,x,y,chi_bot]

theorem realize_line {q : End ℂ V} (hq : q = 0) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ∃ (M : Resolution (Path.line q n)) (F : End ℂ M.H),
      Induces (Path.line q n).q M.π (grading q z n) F ∧
        data F M.A M.B = Data.scale (finrank ℂ V) (Data.state z n) := by
  induction n with
  | zero =>
    subst q
    have m : Model (0 : End ℂ V) LinearMap.id := by
      refine ⟨fun _ => rfl,fun _ => rfl,fun x _ hx => ⟨0,hx.symm⟩,fun x => ⟨x,rfl,rfl⟩⟩
    exact ⟨Resolution.initial m,twin (-1) LinearMap.id,fun _ _ => rfl,at_zero⟩
  | succ n ih =>
    obtain ⟨M,F,u,x⟩ := ih
    obtain ⟨N,Z,v,y⟩ := realize_step M (Path.valid (by rw [hq]; simp) n)
      (colored hq z n) hz (Mirror.preserves q z n) (Mirror.preserves q z (n+1)) u
    exact ⟨N,Z,v,y.trans ((congrArg (Data.next z) x).trans (Data.next_scale _ _ _))⟩

theorem signed_closed {q : End ℂ V} (hq : q = 0) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    homTrace (Path.line q n).close (twin z (grading q z n)) =
      (finrank ℂ V : ℂ) * Data.close z (Data.state z n) := by
  obtain ⟨M,F,u,x⟩ := realize_line hq hz n
  have c := colored hq z n
  have h : (Path.line q n).Valid := Path.valid (by rw [hq]; simp) n
  have hw := chi_on_cycles M.model c.q hz u (M.left.comp M.right h.b_cycles)
    (fun a ha => h.a_cycles _ (h.b_cycles a ha)) c.ends
  rw [← Data.close_scale,← x]
  exact (close_trace c.q c.ends hz).trans (by
    rw [← hw,← hom_trace_eq M.model c.q hz u]
    rfl)

end SmallCoupling.Graded
