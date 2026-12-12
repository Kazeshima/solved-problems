import StarCover.Path

/-!
The local obstruction. If no row is both high and dominant, the
symmetric choice d = f = g = 1 works. Otherwise move the dominant row
until either the three rows balance or the endpoint bound pays for it.
-/

namespace StarCover
noncomputable section

variable {t z : ℝ} {p q r : Port}
variable {A : Row t z p q r} {B : Row t z q r p} {C : Row t z r p q}

theorem Verdict.rotate (h : Verdict B C A) : Verdict A B C := by
  unfold Verdict at *
  linarith only [h]

theorem dominant {u : Dials t} (hu : Path A B C 1 u)
    (hw : 1*A.ω ≤ 2) (hg : 0 ≤ gap A B C 1 u) : Verdict A B C := by
  have hh : 1 ≤ A.far := (le_div_iff₀ A.ω_pos).mpr hw
  obtain ⟨y,hy⟩ := B.allowed_exists zero_lt_one (1+A.far)
  obtain ⟨w,hw'⟩ := C.allowed_exists zero_lt_one (A.far+1)
  let v : Dials t := (A.endPoint,y,w)
  have he : Path A B C A.far v := ⟨A.far_selection,hy,hw'⟩
  rcases le_total (gap A B C A.far v) 0 with hl|hr
  · exact path_balance hh ⟨u,hu,hg⟩ ⟨v,he,hl⟩
  obtain ⟨n,k,P,hs⟩ := A.far_packet
  obtain ⟨_,⟨m,l,Q⟩,⟨i,j,R⟩⟩ := he.packets ⟨hh,le_rfl⟩
  have hp := far_paid A Q R hs
  change 0 ≤ A.value A.far 2 A.endPoint - B.value 1 (1+A.far) v.2.1 -
    C.value 1 (A.far+1) v.2.2 at hr
  rw [show (2:ℝ) = 1+1 by norm_num] at P hp hr
  have hq := Q.positive
  have hs' := R.positive
  exact conclude P Q R hp
    (Q.paid R P le_rfl hh (by linarith) (by norm_num) (fun _ => by linarith))
    (R.paid P Q hh le_rfl (by norm_num) (by linarith) (fun _ => by linarith))

theorem start_cap (hn : ¬ Verdict A B C) {x y w : Knob t}
    (hx : A.Allowed 1 2 x) (hy : B.Allowed 1 2 y) (hw : C.Allowed 1 2 w)
    (ha : 1*A.ω ≤ 2) :
    A.value 1 2 x ≤ B.value 1 2 y + C.value 1 2 w := by
  by_contra! h
  have hd : Path A B C 1 (x,y,w) := by
    refine ⟨hx,?_,?_⟩
    · simpa only [one_add_one_eq_two] using hy
    · simpa only [one_add_one_eq_two] using hw
  apply hn
  apply dominant hd ha
  change 0 ≤ A.value 1 2 x - B.value 1 (1+1) y - C.value 1 (1+1) w
  rw [one_add_one_eq_two]
  linarith only [h]

/-- Every triple satisfying the local comparison tests has
nonpositive weighted difference for the eliminated site's insertion. -/
theorem balancing (A : Row t z p q r) (B : Row t z q r p) (C : Row t z r p q) :
    z ≤ ratio A.s * p.single + ratio B.s * q.single + ratio C.s * r.single := by
  change Verdict A B C
  by_contra hn
  have hn' : ¬ Verdict B C A := fun h => hn h.rotate
  have hn'' : ¬ Verdict C A B := fun h => hn' h.rotate
  obtain ⟨x,hx⟩ := A.allowed_exists zero_lt_one 2
  obtain ⟨y,hy⟩ := B.allowed_exists zero_lt_one 2
  obtain ⟨w,hw⟩ := C.allowed_exists zero_lt_one 2
  obtain ⟨n,k,P⟩ := A.offers_of_allowed zero_lt_one le_rfl (fun _ => rfl) hx
  obtain ⟨m,l,Q⟩ := B.offers_of_allowed zero_lt_one le_rfl (fun _ => rfl) hy
  obtain ⟨i,j,R⟩ := C.offers_of_allowed zero_lt_one le_rfl (fun _ => rfl) hw
  have hp := P.paid Q R le_rfl le_rfl le_rfl le_rfl (start_cap hn hx hy hw)
  have hq := Q.paid R P le_rfl le_rfl le_rfl le_rfl (start_cap hn' hy hw hx)
  have hr := R.paid P Q le_rfl le_rfl le_rfl le_rfl (start_cap hn'' hw hx hy)
  have h2 : (2:ℝ) = 1+1 := by norm_num
  apply hn
  exact conclude (f := 1) (g := 1) (d := 1)
    (by rw [← h2]; exact P) (by rw [← h2]; exact Q) (by rw [← h2]; exact R) hp hq hr

end
end StarCover
