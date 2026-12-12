import Toothpick.Stencil

namespace Toothpick

theorem anchor_iff (q : Board) (p : Site) : anchor p ∈ cellHearts q ↔ p ∈ hearts q := by
  have hd : facing (anchor p).1 (anchor p).2 = p.2.2 :=
    congrArg (fun z : Site => z.2.2) (site_anchor p)
  change rotated q _ _ _ ↔ Heart q _ _ _
  rw [hd]
  obtain ⟨u,v,d⟩ := p
  cases d with
  | left => exact read_left q u v
  | right => exact read_right q u v
  | up => exact read_up q u v
  | down => exact read_down q u v

theorem site_iff (q : Board) (p : Cell) : site p ∈ hearts q ↔ p ∈ cellHearts q := by
  rw [← anchor_iff, anchor_site]

theorem cell_count (q : Board) : (cellHearts q).ncard = (hearts q).ncard := by
  refine Set.ncard_congr (fun p _ => site p) (fun p h => (site_iff q p).mpr h) ?_ ?_
  · intro a b _ _ he
    exact (anchor_site a).symm.trans ((congrArg anchor he).trans (anchor_site b))
  · intro b hb
    exact ⟨anchor b, (anchor_iff q b).mpr hb, site_anchor b⟩

end Toothpick
