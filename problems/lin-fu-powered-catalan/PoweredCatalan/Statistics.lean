import PoweredCatalan.Paths

/-! Statistics of histories. A sentinel M lies above the entire alphabet. -/

namespace PoweredCatalan
open Op Finset

def Alphabet (M : ℕ) (a : Word) : Prop :=
  a.Pairwise (· < ·) ∧ ∀ x ∈ a, 0 < x ∧ x < M

variable {a b : Word} {M x i r j k : ℕ} {w : Trace} {o : Op}

theorem Alphabet.cons (h : Alphabet M (x :: a)) :
    (0 < x ∧ x < M) ∧ (∀ y ∈ a, x < y) ∧ Alphabet M a := by
  obtain ⟨hl,ht⟩ := List.pairwise_cons.mp h.1
  exact ⟨h.2 _ (.head _),hl,ht,fun y hy => h.2 _ (.tail _ hy)⟩

theorem Alphabet.sub (h : Alphabet M a) (hs : b.Sublist a) : Alphabet M b :=
  ⟨h.1.sublist hs,fun y hy => h.2 y (hs.subset hy)⟩

theorem Alphabet.nodup (h : Alphabet M a) : a.Nodup :=
  List.Pairwise.imp Nat.ne_of_lt h.1

def births : Op → ℕ
  | leaf => 1
  | _ => 0

def hit : Op → ℕ
  | join _ _ 0 => 1
  | _ => 0

def tick : Op → ℕ
  | leaf => 0
  | join i b _ => if b = 0 ∧ i ≠ 0 then 0 else 1

def flag : Op → Bool
  | join 0 0 _ => true
  | _ => false

def total (g : Op → ℕ) : Trace → ℕ
  | [] => 0
  | (_,o)::s => g o + total g s

abbrev adds := total births
abbrev hits := total hit
abbrev ticks := total tick

def stop (M : ℕ) : Trace → ℕ
  | [] => M
  | (x,o)::s => if o = leaf then min x (stop M s) else stop M s

def lastHit : Trace → ℕ
  | [] => 0
  | (x,o)::s => if hit o = 1 then max x (lastHit s) else lastHit s

def flags (d : ℕ) : Trace → Finset ℕ
  | [] => ∅
  | (x,o)::s => if flag o ∧ x < d then insert x (flags d s) else flags d s

/-- Arity before the (forced) last merge on a closed history. -/
def fan : Trace → ℕ
  | [] => 0
  | _::s => width 1 s

def pivot (M : ℕ) (w : Trace) : ℕ :=
  if w = [] then M else min (lastHit w) (stop M w)

@[simp] theorem flags_mem {d u : ℕ} :
    u ∈ flags d w ↔ u < d ∧ ∃ o, (u,o) ∈ w ∧ flag o := by
  induction w with
  | nil => simp [flags]
  | cons p w ih =>
    rcases p with ⟨v,j⟩
    simp only [flags,List.mem_cons,Prod.mk.injEq,or_and_right,exists_or]
    by_cases h : u = v
    · subst v
      simp only [and_self, true_and, exists_eq_left, eq_self_iff_true]
      split <;> simp only [mem_insert,eq_self_iff_true,true_or,ih] <;> tauto
    · split <;> simp [h,ih]

theorem flags_subset (d : ℕ) (w : Trace) : flags d w ⊆ (labels w).toFinset := by
  intro u hu
  obtain ⟨o,ho,_⟩ := (flags_mem.mp hu).2
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,o),ho,rfl⟩)

theorem stop_mem (M : ℕ) (w : Trace) : stop M w = M ∨ stop M w ∈ labels w := by
  induction w with
  | nil => exact .inl rfl
  | cons z s ih =>
    rcases z with ⟨v,j⟩
    simp only [stop,labels_cons,List.mem_cons]
    split
    · rw [min_def]
      split <;> tauto
    · tauto

theorem hit_mem (w : Trace) : lastHit w = 0 ∨ lastHit w ∈ labels w := by
  induction w with
  | nil => exact .inl rfl
  | cons z s ih =>
    rcases z with ⟨v,j⟩
    simp only [lastHit,labels_cons,List.mem_cons]
    split
    · rw [max_def]
      split <;> tauto
    · tauto

theorem stop_lt (hv : Alphabet M (x::labels w)) : x < stop M w := by
  rcases stop_mem M w with h|h
  · rw [h]; exact hv.cons.1.2
  · exact hv.cons.2.1 _ h

theorem stop_le (M : ℕ) (w : Trace) : stop M w ≤ M := by
  induction w with
  | nil => exact le_rfl
  | cons z s ih =>
    rcases z with ⟨v,j⟩
    rw [stop]
    split
    · exact (min_le_right _ _).trans ih
    · exact ih

theorem close_ticks (x : ℕ) (s : Trace) : ticks (close x s) = 1 + ticks s := by
  simp [ticks,total,close,rootStep,tick]

theorem close_adds (x : ℕ) (s : Trace) : adds (close x s) = adds s := by
  simp [adds,total,close,rootStep,births]

theorem close_stop (x M : ℕ) (s : Trace) : stop M (close x s) = stop M s := by
  simp [close,rootStep,stop]

theorem close_q (x M : ℕ) (s : Trace) :
    pivot M (close x s) = min (max x (lastHit s)) (stop M s) := by
  simp [pivot,close,rootStep,hit,lastHit,stop]

end PoweredCatalan
