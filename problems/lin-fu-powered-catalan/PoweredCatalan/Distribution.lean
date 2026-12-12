import PoweredCatalan.Permutes

/-!
Two joint distributions proved simultaneously, over arbitrary ordered
alphabets. All sums below allow arbitrary integer-valued tests.
-/

noncomputable section
namespace PoweredCatalan
open Finset

def Matches (M : ℕ) (a : Word) : Prop :=
  ∀ (m : Bool) (f : View → ℤ),
  ∑ w ∈ avoiders a, f (observe m (permView M w)) =
  ∑ w ∈ closed a, f (observe m (hist M w))

def weight (x : ℕ) (r : Word) (m : Bool) (f : View → ℤ) (u v : View) : ℤ :=
  if high r < u.top then f (observe m (glue x r u (bridge r v))) else 0

def charge (M x : ℕ) (r : Word) (m : Bool) (f : View → ℤ) (u : View) : ℤ :=
  ∑ v ∈ paths 0 r, if high r < u.top then
    f (observe m (glue x r u (openPart M r v))) else 0

variable {M x : ℕ} {a p r : Word}

theorem weight_keep (x : ℕ) (r : Word) (m : Bool) (f : View → ℤ) (u v : View) :
    weight x r m f (observe true u) (observe m v) = weight x r m f u v := by
  unfold weight
  rw [observe_glue]; rfl

theorem charge_keep (M x : ℕ) (r : Word) (m : Bool) (f : View → ℤ) (u : View) :
    charge M x r m f (observe true u) = charge M x r m f u := rfl

theorem components (ha : Alphabet M r) (hr : Matches M r)
    (x : ℕ) (m : Bool) (f : View → ℤ) (u : View) :
    ∑ v ∈ avoiders r, weight x r m f u (permView M v) =
    charge M x r m f u := by
  have hh := hr m (weight x r m f (observe true u))
  simp only [weight_keep] at hh
  rw [hh]
  by_cases ht : high r < u.top
  · simp only [weight,charge,if_pos ht]
    exact swap_part ha x u m f
  · simp [weight,charge,ht]

theorem same_split (ha : Alphabet M r) (hp : Matches M p) (hr : Matches M r)
    (x : ℕ) (m : Bool) (f : View → ℤ) :
    ∑ l ∈ avoiders p, ∑ v ∈ avoiders r, weight x r m f (permView M l) (permView M v) =
    ∑ t ∈ closed p, charge M x r m f (hist M t) := by
  have hh := hp true (charge M x r m f)
  simp only [charge_keep] at hh
  rw [← hh]
  exact sum_congr rfl fun l _ => components ha hr x m f _

/-- This is the induction that requires both kinds of view. -/
theorem match_all (ha : Alphabet M a) : Matches M a := by
  suffices hh : ∀ n : ℕ, ∀ b : Word, b.length = n → Alphabet M b → Matches M b from
    hh _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb h m f
    cases b with
    | nil =>
      have he : avoiders [] = {[]} := by
        ext u
        rw [mem_avoiders,mem_singleton]
        exact ⟨fun g => g.1.eq_nil,by rintro rfl; exact ⟨.nil,avoid_nil⟩⟩
      rw [he,sum_singleton]
      have hc : closed [] = {[]} := by simp [closed,paths,width,filter_singleton]
      rw [hc,sum_singleton]
      simp only [permView,rmin,lmin,List.reverse_nil,rmax,records,asc,
        List.headD_nil,riseTop,filter_empty,card_empty,hist,fan,hits,ticks,
        adds,total,lastHit,stop,flags]
    | cons x a =>
      rw [permutation_split h (fun v => f (observe m v)),
          history_split h (fun v => f (observe m v))]
      apply sum_congr rfl
      rintro ⟨p,r⟩ hi
      have g := mem_splits.mp hi
      have hl := g.lengths
      have hs := h.cons.2.2
      have hp := hs.sub g.subLeft
      have hr := hs.sub g.subRight
      rw [List.length_cons] at hb
      exact same_split hr (ih p.length (by omega) p rfl hp)
        (ih r.length (by omega) r rfl hr) x m f

end PoweredCatalan
