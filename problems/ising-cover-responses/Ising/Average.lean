import Ising.Decomposition

/-! Evaluation of a marked monomial when its sites have been isolated. -/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} [Fintype V] [DecidableEq V]
  (H : Data (V × Bool) A) (B : Finset A)

def avg (f : Func V) : S := ∑ ρ, H.weight B ρ * f ρ

theorem avg_one : H.avg B 1 = H.Z B := by simp [avg,Z]
theorem avg_add (f g : Func V) : H.avg B (f+g) = H.avg B f + H.avg B g := by
  simp [avg,mul_add,sum_add_distrib]
theorem avg_scale (b : S) (f : Func V) :
    H.avg B (fun ρ => b * f ρ) = b * H.avg B f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun ρ _ => by ring

def put (ρ : Pairing V) (x : V) (y z : Bool) : Pairing V :=
  Function.update (Function.update ρ (x,true) y) (x,false) z

omit [Fintype V] in
theorem side_true (ρ : Pairing V) (x : V) (y z : Bool) :
    side true (put ρ x y z) = Function.update (side true ρ) x y := by
  funext v
  by_cases h : v = x
  · subst v; simp [side, put]
  · simp [side, put,Function.update_of_ne,h]
omit [Fintype V] in
theorem side_false (ρ : Pairing V) (x : V) (y z : Bool) :
    side false (put ρ x y z) = Function.update (side false ρ) x z := by
  funext v
  by_cases h : v = x
  · subst v; simp [side, put]
  · simp [side, put,Function.update_of_ne,h]

def localOutside (L : List V) (f : Func V) : Prop :=
  ∀ x ∈ L, ∀ ρ y z, f (put ρ x y z) = f ρ

theorem avg_mark {x : V} (hx : ∀ i, H.free B (x,i)) (L : List V) (hL : x ∈ L)
    {f : Func V} (hf : localOutside L f) :
    H.avg B (monomial L * f) =
     (∑ y, ∑ z, site y * site z * (dis y z)^L.count x) * H.avg B (monomial (dropSite x L) * f) := by
  unfold avg
  rw [H.resample (hx false),H.resample (hx true),Finset.mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [Finset.mul_sum,Finset.sum_mul,Pi.mul_apply]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  change H.weight B ρ *
    (site y * (site z * (monomial L (put ρ x y z) * f (put ρ x y z)))) = _
  rw [hf x hL, monomial, side_true,side_false, marks_update]
  unfold monomial
  ring

/-- After summation a marked monomial is a nonnegative monomial in w.
The multiplier does not depend on the observable off its support. -/
theorem evaluate_marks (L : List V) :
    ∃ r : S, (∀ k, Good k r) ∧
      ∀ (H : Data (V × Bool) A) (B : Finset A), (∀ x ∈ L, ∀ i, H.free B (x,i)) →
      ∀ f : Func V, localOutside L f → H.avg B (monomial L * f) = r * H.avg B f := by
  generalize he : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases h0 : L = []
    · subst L
      have hh : monomial ([] : List V) = 1 := rfl
      exact ⟨1,fun _ => Good.one,fun _ _ _ f _ => by rw [hh,one_mul,one_mul]⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L h0
    have hl : (dropSite x L).length < L.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp⟩
    obtain ⟨d,hd,hd'⟩ := ih _ (hl.trans_eq he) (dropSite x L) rfl
    let r := ∑ y, ∑ z, site y * site z * (dis y z)^L.count x
    have hr : ∀ k, Good k r := by
      intro k
      rcases dis_avg _ (List.count_pos_iff.mpr hx) with h|h
      · exact (show r = 0 from h).symm ▸ Good.zero
      · rw [show r = W * c (1/2) from h]
        exact Good.X.mul (Good.const (by norm_num))
    refine ⟨r*d,fun k => (hr k).mul (hd k),?_⟩
    intro H B hs f hf
    rw [H.avg_mark B (hs _ hx) L hx hf, hd' H B (fun a ha => hs a (List.mem_filter.mp ha).1) f
      (fun a ha => hf a (List.mem_filter.mp ha).1), mul_assoc]
end Ising.Data
