import ConvexPatterns.Tracks
import ConvexPatterns.Domino

/-! A valley starts and ends in the top band. Its two outer gaps
are the width of that band, so the valleys may be joined in any order. -/
namespace ConvexPatterns
open LocalConvex List

def leftArm (r t : ℕ) := sample (slot r t 0) 1 (finish r t 0)
def rightArm (r t : ℕ) := sample (slot r t 1) 0 (finish r t 1 + 1)
def valley (r t : ℕ) := (leftArm r t).reverse ++ rightArm r t

variable {p q : List ℕ} {r t e i : ℕ}

def InBand (r : ℕ) (p : List ℕ) : Prop :=
  ∃ x a b y, Segment 3 p x a b y ∧ a+stride r = x ∧ b+stride r = y ∧
    band r ≤ x ∧ x < size r ∧ band r ≤ y ∧ y < size r

theorem band_join (hp : InBand r p) (hq : InBand r q) : InBand r (p++q) := by
  obtain ⟨x,a,b,y,h,hx,hy,hx',hx'',hy',hy''⟩ := hp
  obtain ⟨z,c,d,w,h',hz,hw,hz',hz'',hw',hw''⟩ := hq
  unfold size at *
  exact ⟨x,a,d,w,h.join h' (by omega) (by omega),hx,hw,hx',hx'',hw',hw''⟩

theorem slot_zero (r t e : ℕ) : slot r t e 0 = floorAt r t := by simp [slot]

theorem left_shape (ht : t < r) :
    Segment 3 (leftArm r t) (floorAt r t+1) (floorAt r t+4)
      (slot r t 0 (finish r t 0-1)) (slot r t 0 (finish r t 0)) := by
  have hh := stride_ge r
  have hl := finish_ge ht (show 0 ≤ 1 by decide)
  have he := sample_segment (slot r t 0) 1 (finish r t 0) (by omega) (slot_good ht (by omega))
  rw [show 1+finish r t 0-2=finish r t 0-1 by omega,
      show 1+finish r t 0-1=finish r t 0 by omega] at he
  have h₁ : slot r t 0 1 = floorAt r t + 1 := by rw [slot,if_pos (by omega)]
  have h₂ : slot r t 0 (1+1) = floorAt r t + 4 := by rw [slot,if_pos (by omega)]
  rw [h₁,h₂] at he
  exact he

theorem right_shape (ht : t < r) :
    Segment 3 (rightArm r t) (floorAt r t) (floorAt r t+2)
      (slot r t 1 (finish r t 1-1)) (slot r t 1 (finish r t 1)) := by
  have hh := stride_ge r
  have hl := finish_ge ht (show 1 ≤ 1 by decide)
  have he := sample_segment (slot r t 1) 0 (finish r t 1+1) (by omega) (slot_good ht (by omega))
  rw [show 0+(finish r t 1+1)-2=finish r t 1-1 by omega,
      show 0+(finish r t 1+1)-1=finish r t 1 by omega] at he
  have h₂ : slot r t 1 (0+1) = floorAt r t + 2 := by rw [slot,if_pos (by omega)]
  rw [slot_zero,h₂] at he
  exact he

theorem valley_band (ht : t < r) : InBand r (valley r t) := by
  have hh := (left_shape ht).rev.join (right_shape ht) (by omega) (by omega)
  refine ⟨_,_,_,_,hh,end_gap ht (by decide),end_gap ht (by decide),?_⟩
  rw [end_slot ht (by decide),end_slot ht (by decide)]
  have h₁ := residue_bounds ht (show 0 ≤ 1 by decide)
  have h₂ := residue_bounds ht (show 1 ≤ 1 by decide)
  unfold size
  omega

theorem valleys_band (hp : ∀ t ∈ p, t < r) (hn : p ≠ []) :
    InBand r (p.flatMap (valley r)) := by
  induction p with
  | nil => contradiction
  | cons a t ih =>
    rw [flatMap_cons]
    have hh := valley_band (hp a (by simp))
    by_cases h : t = []
    · simpa [h] using hh
    · exact band_join hh (ih (fun u hu => hp u (by simp [hu])) h)

end ConvexPatterns
