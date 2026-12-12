import PoweredCatalan.Retained
import PoweredCatalan.Right

/-! The two simultaneous distributions. A view of type false retains
all six statistics. Type true omits the arity, retaining the early
marks instead. -/

namespace PoweredCatalan
open Finset

structure View where
  k : ℕ
  l : ℕ
  b : ℕ
  a : ℕ
  first : ℕ
  top : ℕ
  bits : Finset ℕ
  deriving DecidableEq

def observe : Bool → View → View
  | false, v => { v with bits := ∅ }
  | true, v => { v with k := 0 }

def hist (M : ℕ) (w : Trace) : View :=
  ⟨fan w,hits w,ticks w,adds w,lastHit w,stop M w,flags (stop M w) w⟩

structure Part where
  d : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  bits : Finset ℕ

def openPart (M : ℕ) (r : Word) (s : Trace) : Part :=
  ⟨stop M s, width 0 s, adds s, ticks s + nonempty r, flags (stop M s) s⟩

def bridge (r : Word) (v : View) : Part :=
  let d := if r = [] then v.top else min v.first v.top
  ⟨d,v.k,v.a + nonempty r,v.b,v.bits.filter (· < d)⟩

def glue (x : ℕ) (r : Word) (u : View) (z : Part) : View :=
  ⟨1 + z.k, 1 + u.l,
   1 + u.b + z.b - nonempty r - (u.bits.filter (· < high r)).card,
   u.a + z.a, max x u.first,
   if r = [] then u.top else z.d,
   if r = [] then insert x u.bits else z.bits⟩

variable {M x : ℕ} {a r : Word} {w s t : Trace}

theorem hist_bridge (M : ℕ) (hw : labels w = r) :
    bridge r (hist M w) =
    ⟨pivot M w,fan w,adds w + nonempty r,ticks w,flags (pivot M w) w⟩ := by
  subst r
  have he : (if labels w = [] then stop M w else min (lastHit w) (stop M w)) =
      pivot M w := by
    cases w with
    | nil => rfl
    | cons z w => simp [pivot,labels]
  have hl : pivot M w ≤ stop M w := by
    unfold pivot
    split
    · subst w; exact le_rfl
    · exact min_le_right _ _
  simp only [bridge,hist,he,low_mono hl]

theorem observe_glue (x : ℕ) (r : Word) (u v : View) (m : Bool) :
    observe m (glue x r (observe true u) (bridge r (observe m v))) =
      observe m (glue x r u (bridge r v)) := by
  cases m <;> rfl

theorem swap_part (ha : Alphabet M r) (x : ℕ) (u : View) (m : Bool) (f : View → ℤ) :
    ∑ w ∈ closed r, f (observe m (glue x r u (bridge r (hist M w)))) =
    ∑ w ∈ paths 0 r, f (observe m (glue x r u (openPart M r w))) := by
  calc
    _ = ∑ w ∈ closed r, f (observe m (glue x r u
      ⟨pivot M w,fan w,adds w + nonempty r,ticks w,flags (pivot M w) w⟩)) := by
      apply sum_congr rfl
      intro w hw
      rw [hist_bridge M (mem_closed.mp hw).1]
    _ = _ := by
      cases m with
      | false => exact swap_pivot ha (fun d k a b => f (observe false
          (glue x r u ⟨d,k,a,b,∅⟩)))
      | true => exact right_flags ha (fun d a b flags => f (observe true
          (glue x r u ⟨d,0,a,b,flags⟩)))

theorem Weave.compat (h : Weave t s w) (ha : Alphabet M (x :: labels w)) :
    high (labels s) < stop M t := by
  have hs := stop_lt (ha.sub (h.parts.subLeft.cons₂ x))
  exact (high_test (by omega)).mpr (h.admissible ha.cons.2.2)

theorem Weave.glue_hist (h : Weave t s w) (ha : Alphabet M (x :: labels w))
    (ht : width 1 t = 1) :
    hist M (close x w) = glue x (labels s) (hist M t) (openPart M (labels s) s) := by
  obtain ⟨hh,hp,ha',_⟩ := h.easy M
  have he : stop M w = if labels s = [] then stop M t else stop M s := by
    by_cases hn : s = []
    · subst s; rw [h.same]; rfl
    · rw [if_neg (labels_ne.mpr hn), h.final_stop ha.cons.2.2 hn]
  have h1 : hits (close x w) = 1 + hits t := by rw [← hh]; rfl
  have h2 : lastHit (close x w) = max x (lastHit t) := by rw [← hp]; rfl
  have h3 : fan (close x w) = 1 + width 0 s := by
    rw [close,fan,h.sizes,ht,Nat.add_comm]
  have h4 := h.loss ha.cons.2.2
  have h5 : labels s = [] ↔ s = [] := by simp [labels]
  simp only [hist,glue,openPart,h1,h2,h3,close_ticks,close_adds,close_stop,
    h.final_marks ha ht,ha',low_mono (h.compat ha).le]
  simp only [he,h5]
  congr 1
  omega

end PoweredCatalan
