import PoweredCatalan.Pivot

/-!
Insert one distinguished unary step without changing the state.
Labels increase along the list, so this insertion is at the indicated
rank. The step may replace the old final merge in a closed history.
-/

namespace PoweredCatalan
open Op Finset

variable {M c x d : ℕ} {a p r : Word} {w s t : Trace}

def unary (c x : ℕ) (s : Trace) : Event := (x,join 0 0 (width c s - 1))

theorem unary_fit (h : 0 < width c s) :
    Fits (width c s) (unary c x s).2 ∧ act (width c s) (unary c x s).2 = width c s := by
  simp [unary,Fits,act]
  omega

theorem flag_unique {o : Op} (hv : Fits (width c s) o) (hf : flag o) :
    (x,o) = unary c x s := by
  cases o with
  | leaf => simp [flag] at hf
  | join i b r =>
    cases i <;> cases b <;> simp [flag] at hf
    simp [unary]
    simp only [Fits] at hv
    omega

def plant (c x : ℕ) (t s : Trace) := t ++ unary c x s :: s

theorem plant_base (t : Trace) (h : 0 < width c s) :
    width c (plant c x t s) = width c (t ++ s) ∧
    (Walk c (plant c x t s) ↔ Walk c (t ++ s)) := by
  induction t with
  | nil =>
    obtain ⟨h1,h2⟩ := unary_fit (x:=x) h
    exact ⟨h2, and_iff_left h1⟩
  | cons z t ih =>
    rcases z with ⟨y,o⟩
    rw [show plant c x ((y,o)::t) s = (y,o)::plant c x t s from rfl,
      List.cons_append,width,width,Walk,Walk,ih.1,ih.2]
    trivial

theorem plant_scores (M c x : ℕ) (t s : Trace) :
    adds (plant c x t s) = adds (t++s) ∧ ticks (plant c x t s) = ticks (t++s)+1 ∧
    stop M (plant c x t s) = stop M (t++s) ∧
    max x (lastHit (plant c x t s)) = max x (lastHit (t++s)) := by
  induction t with
  | nil =>
    simp [adds,ticks,plant,total,unary,births,tick,stop,lastHit, Nat.add_comm]
    split <;> omega
  | cons z t ih =>
    rcases z with ⟨y,o⟩
    rw [show plant c x ((y,o)::t) s = (y,o)::plant c x t s from rfl,
      List.cons_append]
    obtain ⟨ha,hb,hc,hd⟩ := ih
    simp only [adds,ticks,total] at ha hb ⊢
    rw [ha,hb,stop,stop,hc,lastHit,lastHit]
    split_ifs <;> omega

theorem plant_flags (h : x < d) (c : ℕ) (t s : Trace) :
    flags d (plant c x t s) = insert x (flags d (t++s)) := by
  induction t with
  | nil => simp [plant,unary,flags,flag,h]
  | cons z t ih =>
    rcases z with ⟨y,o⟩
    rw [show plant c x ((y,o)::t) s = (y,o)::plant c x t s from rfl,
      List.cons_append,flags,flags,ih]
    split
    · exact Finset.insert_comm _ _ _
    · rfl

theorem lab_append (t s : Trace) : labels (t++s) = labels t ++ labels s := by
  simp [labels]

theorem split_lab (h : labels w = p ++ r) :
    ∃ t s, w = t++s ∧ labels t = p ∧ labels s = r := by
  induction p generalizing w with
  | nil => exact ⟨[],w,rfl,rfl,h⟩
  | cons x p ih =>
    cases w with
    | nil => simp at h
    | cons z w =>
      rcases z with ⟨y,o⟩
      rw [labels_cons,List.cons_append] at h
      obtain ⟨rfl,h'⟩ := List.cons.inj h
      obtain ⟨t,s,rfl,ht,hs⟩ := ih h'
      exact ⟨(y,o)::t,s,rfl,by rw [labels_cons,ht],hs⟩

theorem len_lab (h : labels w = p) : w.length = p.length :=
  (length_labels w).symm.trans (congrArg List.length h)

def splice (c x n : ℕ) (w : Trace) := plant c x (w.take n) (w.drop n)
def removeAt (n : ℕ) (w : Trace) := w.take n ++ w.drop (n+1)

theorem split_splice (c x : ℕ) (ht : labels t = p) (s : Trace) :
    splice c x p.length (t++s) = plant c x t s := by
  rw [splice,←len_lab ht,List.take_left,List.drop_left]

theorem remove_plant (c x : ℕ) (ht : labels t = p) (s : Trace) :
    removeAt p.length (plant c x t s) = t++s := by
  rw [removeAt,plant,← len_lab ht,List.take_left,←List.drop_drop,List.drop_left]
  rfl

theorem suffix_walk (t : Trace) (h : Walk c (t++s)) : Walk c s := by
  induction t with
  | nil => exact h
  | cons z t ih => rcases z with ⟨y,o⟩; exact ih h.1

theorem letters_flag (h : (labels w).Nodup) {o o' : Op}
    (ho : (x,o) ∈ w) (ho' : (x,o') ∈ w) : o = o' := by
  have hd : w.Nodup := List.Nodup.of_map Prod.fst h
  have hh := (List.nodup_map_iff_inj_on (f:=Prod.fst) hd).mp h
  exact (Prod.mk.inj (hh _ ho _ ho' rfl)).2

end PoweredCatalan
