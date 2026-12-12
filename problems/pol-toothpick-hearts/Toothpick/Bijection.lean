import Toothpick.Correspondence
import Mathlib.Data.Set.Card

/-! Folding on the two open half-planes, with central inversion on the second. -/

namespace Toothpick

abbrev Site := ℤ × ℤ × Dir

def hearts (q : Board) : Set Site := {p | Heart q p.1 p.2.1 p.2.2}
def frames (n : ℕ) : Set Site := {p | Frame n p.1 p.2.1 p.2.2}

def toFrame : Site → Site
  | (u,v,d) => if u < v then (u+1,v,d) else (-(v+1),-u,d.swap.opp)

def toHeart : Site → Site
  | (x,y,d) =>
    if x < y ∨ x = y ∧ d = .left then (x-1,y,d) else (-y,-x-1,d.opp.swap)

theorem local_shift (s : Bool) (n : ℕ) {u v : ℤ} (h : u < v) (d : Dir) :
    Heart (Q s (n+2)) u v d ↔ Frame n (u+1) v d ∧ (u+1 < v ∨ d = .left) := by
  have hh := local_iff s n (x := u+1) (y := v) (by omega) d
  rwa [show u+1-1 = u by omega] at hh

theorem toFrame_spec (s : Bool) (n : ℕ) {p : Site} (h : p ∈ hearts (Q s (n+2))) :
    toFrame p ∈ frames n ∧ toHeart (toFrame p) = p := by
  obtain ⟨u,v,d⟩ := p
  change Heart _ u v d at h
  by_cases hn : u < v
  · obtain ⟨hf, hor⟩ := (local_shift s n hn d).mp h
    have hc : u+1 < v ∨ u+1 = v ∧ d = .left := by
      rcases hor with hh | hd
      · exact .inl hh
      · by_cases hh : u+1 < v
        · exact .inl hh
        · exact .inr ⟨by omega, hd⟩
    rw [toFrame, if_pos hn, toHeart, if_pos hc, show u+1-1 = u by omega]
    exact ⟨hf, rfl⟩
  · have hs : v < u := by
      by_contra hv
      have hh : u = v := by omega
      subst v
      exact seam_no_heart s n u d h
    have hh := (heart_swap s (n+2) u v d).mpr h
    obtain ⟨hf, hor⟩ := (local_shift s n hs d.swap).mp hh
    have hc : ¬(-(v+1) < -u ∨ -(v+1) = -u ∧ d.swap.opp = .left) := by
      rintro (hl | ⟨he,hd⟩)
      · omega
      · have : d.swap = .left := hor.resolve_left (by omega)
        rw [this] at hd
        cases hd
    rw [toFrame, if_neg hn, toHeart, if_neg hc, neg_neg, neg_neg,
        show v+1-1 = v by omega, Dir.opp_opp, Dir.swap_swap]
    exact ⟨(frame_opp n (v+1) u d.swap).mpr hf, rfl⟩

theorem toHeart_spec (s : Bool) (n : ℕ) {p : Site} (h : p ∈ frames n) :
    toHeart p ∈ hearts (Q s (n+2)) ∧ toFrame (toHeart p) = p := by
  obtain ⟨x,y,d⟩ := p
  change Frame n x y d at h
  rw [toHeart]
  split
  next hc =>
    have hxy : x ≤ y := by omega
    have hd : x < y ∨ d = .left := hc.imp_right And.right
    rw [toFrame, if_pos (by omega), show x-1+1 = x by omega]
    exact ⟨(local_iff s n hxy d).mpr ⟨h, hd⟩, rfl⟩
  next hc =>
    have hxy : -x ≤ -y := by omega
    have hd : -x < -y ∨ d.opp = .left := by
      by_cases hl : -x < -y
      · exact .inl hl
      · have he : x = y := by omega
        have hn : d ≠ .left := fun hh => hc (.inr ⟨he, hh⟩)
        right
        cases d with
        | left => exact (hn rfl).elim
        | right => rfl
        | up => rw [Frame, Wide] at h; omega
        | down => rw [Frame, Wide] at h; omega
    have hh := (local_iff s n hxy d.opp).mpr ⟨(frame_opp n x y d).mpr h, hd⟩
    rw [toFrame, if_neg (by omega), show -x-1+1 = -x by omega, neg_neg, neg_neg,
        Dir.swap_swap, Dir.opp_opp]
    exact ⟨(heart_swap s (n+2) (-x-1) (-y) d.opp).mpr hh, rfl⟩

theorem heart_frame_count (s : Bool) (n : ℕ) :
    (hearts (Q s (n+2))).ncard = (frames n).ncard := by
  refine Set.ncard_congr (fun p _ => toFrame p) (fun _ h => (toFrame_spec s n h).1) ?_ ?_
  · intro a b ha hb he
    exact (toFrame_spec s n ha).2.symm.trans ((congrArg toHeart he).trans (toFrame_spec s n hb).2)
  · intro b hb
    exact ⟨toHeart b, (toHeart_spec s n hb).1, (toHeart_spec s n hb).2⟩

end Toothpick
