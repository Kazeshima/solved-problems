import Shared.Colour
import Shared.Delay

/-!
Two masks of one output. After common steps, either a constant
prefix can be removed or an excursion has complementary tags.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {b : Bool}

def Twin (m : Mask α) : Prop :=
  ∃ (b : Bool) (x : α) (r : Mask α), m = (b,x)::r ∧ Burst b 1 r ∧ Same m (flip m) ∧ (ins m).Nodup

private theorem paired (h : Same (l++r) (m++n)) (k : Same r n) : Same l m := by
  rcases h with ⟨h₁,h₂,h₃⟩
  rcases k with ⟨k₁,k₂,k₃⟩
  constructor <;> simp_all [ins,base]

private theorem unique_pair (h : Same ((b,x)::l) ((!b,x)::r))
    (hf : Aligned (ins ((b,x)::l)) (base ((b,x)::l))) :
    ∃ a s t, (b,x)::l = a++s ∧ (!b,x)::r = flip a++t ∧ Same s t ∧ Twin a := by
  have he : showWord l = showWord r := (List.cons.inj h.word).2
  have hu : readSide b r = [x] ++ readSide b l := by
    simpa using same_read h.symm b
  have hv : readSide (!b) l = [x] ++ readSide (!b) r := by
    simpa using same_read h (!b)
  have hc' : Aligned (readSide b r) (readSide (!b) l) := by
    rw [hu]
    cases b
    · exact hf.symm
    · exact hf
  obtain ⟨a,p,q,rfl,rfl,hq,ha⟩ := recover b he hu hv hc'
  have k : Same ((b,x)::a) (flip ((b,x)::a)) := paired h hq
  have hw : ins ((b,x)::a) = base ((b,x)::a) := by simpa [ins,base] using k.left
  have ho : Aligned (ins ((b,x)::a) ++ ins p) (base ((b,x)::a) ++ base p) := by
    cases b <;> simpa [ins,base] using hf
  rw [← hw] at ho
  exact ⟨(b,x)::a,p,q,rfl,rfl,hq,b,x,a,rfl,ha,k,ho.nodup⟩

private theorem leading (x : α) (l r : Mask α) (h : showWord l = showWord r) :
    ∃ a b p q, l = a++p ∧ r = b++q ∧ showWord a = showWord b ∧
        Pure x (showWord a) ∧ ∀ c, p ≠ (c,x)::p.tail := by
  induction l generalizing r with
  | nil => exact ⟨[],[],[],r,rfl,rfl,rfl,fun _ e => by simp at e,by simp⟩
  | cons z l ih =>
    cases r with
    | nil => simp at h
    | cons t r =>
      rcases z with ⟨b,y⟩
      rcases t with ⟨d,a⟩
      obtain ⟨hx,hw⟩ : y = a ∧ showWord l = showWord r := List.cons.inj h
      subst a
      by_cases hy : y = x
      · subst y
        obtain ⟨s,t,p,q,rfl,rfl,he,ha,hb⟩ := ih _ hw
        refine ⟨(b,x)::s,(d,x)::t,p,q,rfl,rfl,by simp [he],?_,hb⟩
        intro a h
        rcases List.mem_cons.mp h with h|h
        · exact h
        · exact ha a h
      · exact ⟨[],[],_,_,rfl,rfl,rfl,fun _ e => by simp at e,by simp [hy]⟩

theorem split_step (h : Same ((b,x)::l) ((!b,x)::r)) (hc : Neat ((b,x)::l)) :
    ∃ a d p q, (b,x)::l = a++p ∧ (!b,x)::r = d++q ∧ Same a d ∧ Same p q ∧
     a ≠ [] ∧ (Pure x (showWord a) ∨ (Twin a ∧ d = flip a)) := by
  have hw : showWord l = showWord r := (List.cons.inj h.word).2
  obtain ⟨s,t,p,q,rfl,rfl,he,ha,hb⟩ := leading x _ _ hw
  have hs : Same (((b,x)::s)++p) (((!b,x)::t)++q) := h
  by_cases hk : Same ((b,x)::s) ((!b,x)::t)
  · refine ⟨_,_,p,q,rfl,rfl,hk,same_cancel hs hk,by simp,Or.inl ?_⟩
    intro a e
    rcases List.mem_cons.mp e with e|e
    · exact e
    · exact ha a e
  have hp : Pure x (showWord ((b,x)::s)) := by
    intro a e
    rcases List.mem_cons.mp e with e|e
    · exact e
    · exact ha a e
  have hf := distinct_start hs (by simp [he]) hp hb hc hk
  obtain ⟨a,m,n,h₁,h₂,h₃,h₄⟩ := unique_pair h hf
  have ne : a ≠ [] := by
    obtain ⟨_,_,_,ha',_⟩ := h₄
    simp [ha']
  exact ⟨a,flip a,m,n,h₁,h₂,paired (by rw [← h₁,← h₂];exact h) h₃,h₃,ne,
    Or.inr ⟨h₄,rfl⟩⟩

end Hughes.Gap.Shared
