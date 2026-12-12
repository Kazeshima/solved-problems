import PoweredCatalan.Reserve

/-! Move the lower threshold for the first leaf across a change of root.
At an internal step the full contribution to the right-minimum statistic
is retained, including the distinction between the two kinds of unary step. -/

namespace PoweredCatalan
open Op Finset

def atCut (f : Test) (u v k a b : ℕ) : ℤ := if u ≤ v then f k a b else 0
def qval (M x : ℕ) (s : Trace) : ℕ := min (max x (lastHit s)) (stop M s)

def sumQ (M x : ℕ) (a : Word) (u : ℕ) (f : Test) : ℤ :=
  ∑ w ∈ paths 1 a, atCut f u (qval M x w) (width 1 w) (adds w + 1) (ticks w)

def sumF (M : ℕ) (a : Word) (u : ℕ) (f : Test) : ℤ :=
  ∑ w ∈ paths 0 a, atCut f u (stop M w) (width 0 w) (adds w) (ticks w)

variable {a : Word} {x y M k u : ℕ} {s : Trace}

theorem high_letters (h : ∀ i ∈ a, u ≤ i) (hs : labels s = a) (hu : u ≤ M) :
    u ≤ stop M s ∧ (lastHit s = 0 ∨ u ≤ lastHit s) := by
  constructor
  · rcases stop_mem M s with e|e
    · exact e.symm ▸ hu
    · exact h _ (hs ▸ e)
  · rcases hit_mem s with e|e
    · exact .inl e
    · exact .inr (h _ (hs ▸ e))

theorem below_cut (ha : Alphabet M (x :: a)) (h : u ≤ x) (f : Test) :
    sumQ M x a u f = sumF M (x::a) u f := by
  have high : ∀ i ∈ x::a, u ≤ i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact h
    · exact le_trans h (ha.cons.2.1 _ e).le
  have hu := le_trans h ha.cons.1.2.le
  unfold sumQ sumF
  refine Eq.trans ?_ ((bare x a f).trans ?_)
  · apply sum_congr rfl
    intro w hw
    have H := (high_letters (fun i hi => high i (.tail _ hi)) (mem_paths.mp hw).1 hu).1
    exact if_pos (le_min (le_max_of_le_left h) H)
  · apply sum_congr rfl
    intro w hw
    exact (if_pos (high_letters high (mem_paths.mp hw).1 hu).1).symm

theorem after_Q (ha : Alphabet M (x::a)) (hx : x < u) (hu : u ≤ M)
    (h : ∀ i ∈ a, u ≤ i) (f : Test) :
    sumQ M x a u f =
    (∑ w ∈ paths 1 a, f (width 1 w) (adds w + 1) (ticks w)) -
      ∑ w ∈ paths 0 a, f (width 0 w + 1) (adds w + 1) (ticks w) := by
  have hs : ∑ w ∈ paths 0 a, f (width 0 w + 1) (adds w + 1) (ticks w) =
      ∑ w ∈ (paths 1 a).filter (fun w => lastHit w = 0),
        f (width 1 w) (adds w + 1) (ticks w) := by
    rw [nohit_paths ha.cons.2.2, sum_image (fun _ _ _ _ g => pad_inj g)]
    apply sum_congr rfl
    intro w _
    rw [pad_width, (pad_stats w).2.1, (pad_stats w).2.2]
  rw [hs,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hl,hh⟩ := high_letters h (mem_paths.mp hw).1 hu
  by_cases hz : lastHit w = 0
  · have hh' : ¬ u ≤ qval M x w := by unfold qval; omega
    simp [atCut,hh',hz]
  · have hh' : u ≤ qval M x w := le_min (le_max_of_le_right (hh.resolve_left hz)) hl
    simp [atCut,hh',hz]

theorem after_F (hx : x < u) (hu : u ≤ M) (h : ∀ i ∈ a, u ≤ i) (f : Test) :
    sumF M (x::a) u f =
    (∑ w ∈ paths 0 (x::a), f (width 0 w) (adds w) (ticks w)) -
      ∑ w ∈ paths 0 a, f (width 0 w + 1) (adds w + 1) (ticks w) := by
  unfold sumF
  rw [step_sum,step_sum (c:=0) (a:=a), ← sum_sub_distrib]
  apply sum_congr rfl
  intro w hw
  have hl := (high_letters h (mem_paths.mp hw).1 hu).1
  have hx' : ¬ u ≤ min x (stop M w) := by omega
  have hb : ∑ o ∈ choices (width 0 w), (if o = leaf then
      f (width 0 w + 1) (adds w + 1) (ticks w) else 0) =
      f (width 0 w + 1) (adds w + 1) (ticks w) := by
    rw [sum_ite_eq']
    simp [Fits]
  rw [← hb,← sum_sub_distrib]
  apply sum_congr rfl
  intro o _
  cases o <;> simp [atCut,width,act,adds,ticks,total,births,tick,stop,hx',hl,Nat.add_comm]

def inside (f : Test) (k l d : ℕ) : ℤ :=
  ∑ o ∈ choices k, if o = leaf then 0 else f (act k o) l (tick o + d)

theorem inside_Q (hx : x < u) (hy : y < u) (f : Test) :
    sumQ M x (y::a) u f = sumQ M y a u (inside f) := by
  unfold sumQ
  rw [step_sum]
  apply sum_congr rfl
  intro w _
  have h0 : ¬ u ≤ min y (stop M w) := by omega
  by_cases h : u ≤ qval M y w
  · conv_rhs => unfold atCut; rw [if_pos h]
    apply sum_congr rfl
    intro o _
    have hl : u ≤ min (max x (lastHit w)) (stop M w) := by unfold qval at h; omega
    have hr : u ≤ min (max x (max y (lastHit w))) (stop M w) := by unfold qval at h; omega
    cases o with
    | leaf => simp [atCut,qval,lastHit,hit,stop,h0]
    | join i b r =>
      cases r <;> simp [atCut,qval,lastHit,hit,stop,hl,hr,width,adds,ticks,total,births]
  · conv_rhs => unfold atCut; rw [if_neg h]
    apply sum_eq_zero
    intro o _
    have hl : ¬ u ≤ min (max x (lastHit w)) (stop M w) := by unfold qval at h; omega
    have hr : ¬ u ≤ min (max x (max y (lastHit w))) (stop M w) := by unfold qval at h; omega
    cases o with
    | leaf => simp [atCut,qval,lastHit,hit,stop,h0]
    | join i b r => cases r <;> simp [atCut,qval,lastHit,hit,stop,hl,hr]

theorem inside_F (hx : x < u) (f : Test) :
    sumF M (x::a) u f = sumF M a u (inside f) := by
  unfold sumF
  rw [step_sum]
  apply sum_congr rfl
  intro w _
  have h0 : ¬ u ≤ min x (stop M w) := by omega
  by_cases h : u ≤ stop M w
  · conv_rhs => unfold atCut; rw [if_pos h]
    apply sum_congr rfl
    intro o _
    cases o <;> simp [atCut,stop,h0,h,width,adds,ticks,total,births]
  · conv_rhs => unfold atCut; rw [if_neg h]
    apply sum_eq_zero
    intro o _
    cases o <;> simp [atCut,stop,h0,h]

theorem cut_eq (ha : Alphabet M (x::a)) (hu : u ≤ M) (f : Test) :
    sumQ M x a u f = sumF M (x::a) u f := by
  induction a generalizing x f with
  | nil =>
    rcases le_or_gt u x with hx|hx
    · exact below_cut ha hx f
    have h : ∀ i ∈ ([] : Word), u ≤ i := by simp
    rw [after_Q ha hx hu h,after_F hx hu h,bare]
  | cons y a ih =>
    rcases le_or_gt u x with hx|hx
    · exact below_cut ha hx f
    rcases le_or_gt u y with hy|hy
    · have h : ∀ i ∈ y::a, u ≤ i := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact hy
        · exact le_trans hy (ha.cons.2.2.cons.2.1 _ hi).le
      rw [after_Q ha hx hu h,after_F hx hu h,bare]
    · rw [inside_Q hx hy,inside_F hx,ih ha.cons.2.2]

end PoweredCatalan
