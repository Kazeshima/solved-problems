import Shared.Best
import Shared.Unique

/-!
The first tile of an improvement. Its two end tags differ,
and any proper terminal part of an excursion has a strict
majority of the final tag.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem Twin.words (h : Twin m) : ins m = base m := by
  obtain ⟨_,_,_,_,_,hs,_⟩ := h
  simpa [ins,base] using hs.left

theorem Twin.ne (h : Twin m) : m ≠ [] := by
  obtain ⟨_,_,_,rfl,_⟩ := h
  simp

theorem Twin.last (h : Twin m) (a c : Bool) : tl c m = !hd m a := by
  obtain ⟨b,x,r,rfl,hb,_⟩ := h
  have hn : r ≠ [] := by
    intro he
    have := hb.balance
    simp [he] at this
  obtain ⟨l,⟨d,y⟩,rfl⟩ := last_split r (List.length_pos_iff.mpr hn)
  have := hb.trailing (l:=l) (r:=[(d,y)]) rfl (by simp)
  cases d <;> cases b <;> simp_all

theorem Twin.trailing (h : Twin (l++r)) (hl : l ≠ []) (hr : r ≠ []) :
    (readSide (hd l b) r).length < (readSide (!hd l b) r).length := by
  obtain ⟨c,x,m,he,hb,_⟩ := h
  cases l with
  | nil => contradiction
  | cons z l =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he.symm
    exact hb.trailing rfl hr

theorem Tile.ne (h : Tile m) : m ≠ [] := by
  rcases h with ⟨b,x,u,v,hu,_,_,_,rfl⟩|ht
  · intro he
    have := congrArg List.length he
    simp [hu] at this
  · exact ht.ne

theorem Tile.last (h : Tile m) (a c : Bool) : tl c m = !hd m a := by
  rcases h with ⟨b,x,u,v,hu,hv,_,_,rfl⟩|ht
  · simp [hd_ink hu,tl_ink hv]
  · exact ht.last _ _

theorem chop (h : ink b u ++ r = m++n) (ht : tl b m ≠ b) :
    ∃ k, m = ink b u ++ k ∧ r = k++n ∧ k ≠ [] := by
  induction u generalizing m with
  | nil => exact ⟨m,rfl,h,fun he => ht (by simp [he])⟩
  | cons x u ih =>
    cases m with
    | nil => simp at ht
    | cons z m =>
      obtain ⟨rfl,e⟩ := List.cons.inj h
      obtain ⟨k,rfl,rfl,hk⟩ := ih e (by simpa using ht)
      exact ⟨k,rfl,rfl,hk⟩

theorem Pair.shrink (h : Pair (ink true u ++ m)) (hh : hd m false = true) :
    Pair m := by
  obtain ⟨b,x,v,w,hv,hw,pv,pw,he⟩ := h
  induction u generalizing v with
  | nil => exact ⟨_,_,_,_,hv,hw,pv,pw,he⟩
  | cons y u ih =>
    cases v with
    | nil => contradiction
    | cons z v =>
      obtain ⟨e,he'⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      change ink true u ++ m = ink true v ++ ink (!true) w at he'
      refine ih v ?_ pv.tail he'
      intro he
      subst v
      have hh' : hd (ink true u ++ m) false = true := by
        cases u <;> simp [hh]
      rw [he'] at hh'
      simp [hd_ink hw] at hh'

theorem Pair.act (h : Pair m) : ∃ n, Act m n := by
  obtain ⟨b,x,u,v,hu,hv,pu,pv,rfl⟩ := h
  exact ⟨_,Act.pair hu hv _ ((pu.append pv).eq (pv.append pu) (by simp [Nat.add_comm]))⟩

theorem Act.both (h : Act m n) (b : Bool) : readSide b m ≠ [] := by
  intro he
  have hu : readSide (!(!b)) m = [] := by simpa
  have hv : readSide (!(!b)) n = [] := by simpa [← same_read h.same b]
  have heq : m = n := by
    rw [ink_of_read_empty hu, ink_of_read_empty hv, same_read h.same]
  have := h.heads b
  simp [heq] at this

end Hughes.Gap.Shared
