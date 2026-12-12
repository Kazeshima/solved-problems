import PoweredCatalan.Construct
import PoweredCatalan.Ascents

/-! Strict right-to-left minima. Promotion of the last old zero is
exactly the event counted by a tick. -/

namespace PoweredCatalan

def tall (t : ℕ) : Word → ℕ
  | [] => 0
  | y::w => (if t ≤ y ∧ ∀ z ∈ w, y < z then 1 else 0) + tall t w

variable {w : Word} {s : Trace}

theorem rmin_zero (w : Word) :
    rmin w = (if 0 ∈ w then 1 else 0) + tall 1 w := by
  induction w with
  | nil => simp [rmin,tall]
  | cons y w ih =>
    rw [rmin,tall,ih]
    by_cases hz : y = 0
    · subst y
      have hh : (∀ i ∈ w, 0 < i) ↔ 0 ∉ w := by
        constructor
        · intro h e; exact (Nat.lt_irrefl _) (h _ e)
        · intro h i hi; by_contra hn
          exact h ((show i = 0 by omega) ▸ hi)
      by_cases hw : 0 ∈ w <;> simp [hh,hw]
    · have hp : 1 ≤ y := by omega
      simp only [hp,true_and,List.mem_cons,Ne.symm hz,false_or]
      omega

theorem mask_nil (w : Word) : mask w = [] ↔ ∀ x ∈ w, 1 < x := by
  constructor
  · intro h i hi
    by_contra hn
    have hg : i ∈ mask w := List.mem_filter.mpr ⟨hi,decide_eq_true (by omega)⟩
    rw [h] at hg
    contradiction
  · intro h
    by_contra hn
    have he := List.exists_mem_of_ne_nil _ hn
    obtain ⟨i,hi⟩ := he
    obtain ⟨hi,hl⟩ := List.mem_filter.mp hi
    exact (not_le_of_gt (h i hi)) (of_decide_eq_true hl)

theorem one_tail (w : Word) : (mask w).getLastD 1 =
    (if ∀ x ∈ w, 1 < x then 1 else 0) + (mask w).getLastD 0 := by
  by_cases hn : mask w = []
  · rw [if_pos ((mask_nil w).mp hn),hn]; rfl
  · rw [if_neg (mt (mask_nil w).mpr hn),zero_add]
    cases he : mask w with
    | nil => contradiction
    | cons i z => simp only [List.getLastD_cons]

theorem tall_one (w : Word) :
    tall 1 w = (mask w).getLastD 0 + tall 2 w := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    rw [tall,tall,ih]
    match y with
    | 0 =>
      rw [show mask (0::w) = 0::mask w by simp [mask],List.getLastD_cons]
      simp
    | 1 =>
      rw [show mask (1::w) = 1::mask w by simp [mask],List.getLastD_cons,one_tail]
      simp only [le_rfl,true_and,show ¬ 2 ≤ 1 by decide,false_and,if_false,zero_add,Nat.add_assoc]
    | y+2 =>
      simp [mask]
      omega

theorem tall_down (w : Word) : tall 1 (down w) = tall 2 w := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    change tall 1 (y.pred :: down w) = _
    have hh : (1 ≤ y.pred ∧ ∀ z ∈ down w, y.pred < z) ↔
        (2 ≤ y ∧ ∀ z ∈ w, y < z) := by
      simp only [down,List.mem_map,forall_exists_index,and_imp,
        forall_apply_eq_imp_iff₂,Nat.pred_eq_sub_one]
      constructor
      · rintro ⟨hp,h⟩
        refine ⟨by omega,?_⟩
        intro z hz
        have hh := h z hz
        omega
      · rintro ⟨hp,h⟩
        refine ⟨by omega,?_⟩
        intro z hz
        have hh := h z hz
        omega
    simp only [tall,hh,ih]

theorem rmin_step (hw : 0 ∈ down w) :
    rmin (0::w) = (mask w).getLastD 0 + rmin (down w) := by
  rw [rmin_zero,rmin_zero,if_pos hw,if_pos (.head _),tall_down,tall]
  rw [if_neg (by simp),zero_add,tall_one]
  omega

theorem unroll_has_zero (s : Trace) : 0 ∈ unroll s := by
  cases s with
  | nil => exact .head _
  | cons z s => rcases z with ⟨x,o⟩; exact .head _

theorem unroll_rmin (hs : Walk 1 s) : rmin (unroll s) = 1 + ticks s := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rcases z with ⟨x,o⟩
    rw [Walk] at hs
    obtain ⟨hd,hm⟩ := unpack hs.1 hs.2
    have hh : 0 ∈ down (suffix s o) := by rw [hd]; exact unroll_has_zero _
    change rmin (0::suffix s o) = _
    rw [rmin_step hh,hd,hm,stencil_last,ih hs.1]
    simp only [ticks,total]
    omega

end PoweredCatalan
