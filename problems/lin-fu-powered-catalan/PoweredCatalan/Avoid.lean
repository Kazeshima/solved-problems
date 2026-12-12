import PoweredCatalan.Joint

/-! Literal adjacent 23-1-4 avoidance and splitting at the minimum. -/

namespace PoweredCatalan

def Avoid (a : Word) : Prop :=
  ∀ (p r : Word) (u v j k : ℕ), a = p ++ u :: v :: r →
    [j,k].Sublist r → j < u → u < v → v < k → False

def Safe (u v : ℕ) (s : Word) : Prop :=
  ∀ j k, [j,k].Sublist s → j < u → u < v → v < k → False

def riseTop (M : ℕ) : Word → ℕ
  | [] => M
  | [_] => M
  | u::v::s => if u < v then min v (riseTop M (v::s)) else riseTop M (v::s)

variable {u v j k M x : ℕ} {a s l r : Word}

@[simp] theorem avoid_nil : Avoid [] := by
  intro p r u v j k h
  simp at h

@[simp] theorem avoid_one : Avoid [x] := by
  intro p r u v j k h
  have hh := congrArg List.length h
  simp at hh
  omega

theorem avoid_cons : Avoid (u::v::s) ↔ Safe u v s ∧ Avoid (v::s) := by
  constructor
  · intro h
    exact ⟨fun j k => h [] s u v j k rfl,
      fun p r b c j k e => h (u::p) r b c j k (congrArg (u :: ·) e)⟩
  · rintro ⟨h,g⟩ p r b c j k he
    cases p with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact h j k
    | cons z p => exact g p r b c j k (List.cons.inj he).2

theorem pair_left (h : [j,k].Sublist (s ++ r)) (hk : k ∉ r) : [j,k].Sublist s := by
  induction s with
  | nil => exact (hk (h.subset (by simp))).elim
  | cons y s ih =>
    rcases List.sublist_cons_iff.mp h with e|⟨b,e,g⟩
    · exact .cons _ (ih e)
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact .cons₂ _ (List.singleton_sublist.mpr
        ((List.mem_append.mp (List.singleton_sublist.mp g)).resolve_right hk))

theorem safe_cut (hx : x < u) (hv : v ∉ r) :
    Safe u v (s ++ x :: r) ↔ Safe u v s ∧ (u < v → high r < v) := by
  constructor
  · intro h
    refine ⟨fun j k he => h j k (he.trans (List.sublist_append_left _ _)),?_⟩
    intro huv
    apply (high_test (by omega)).mpr
    intro y hy
    have hh := h x y ((List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy)).trans
      (List.sublist_append_right s (x::r))) hx huv
    have hh' : ¬ v < y := hh
    have hn : v ≠ y := by rintro rfl; contradiction
    omega
  · rintro ⟨h,g⟩ j k he hj huv hk
    have hn : k ∉ x :: r := by
      intro hk'
      rcases List.mem_cons.mp hk' with rfl|e
      · omega
      · have hh := le_high e
        have h' := g huv
        omega
    exact h _ _ (pair_left he hn) hj huv hk

structure Separate (x M : ℕ) (l r : Word) : Prop where
  mid : 0 < x ∧ x < M
  left : ∀ i ∈ l, x < i ∧ i < M
  right : ∀ i ∈ r, x < i ∧ i < M
  apart : l.Disjoint r

namespace Separate

theorem of_perm (ha : Alphabet M (x :: a)) (hp : (l++r).Perm a) :
    Separate x M l r := by
  have ht := ha.cons
  have hb (i : ℕ) (hi : i ∈ l++r) : x < i ∧ i < M :=
    ⟨ht.2.1 i (hp.mem_iff.mp hi), (ht.2.2.2 i (hp.mem_iff.mp hi)).2⟩
  exact ⟨ht.1,fun i hi => hb i (List.mem_append_left _ hi),
    fun i hi => hb i (List.mem_append_right _ hi),
    (List.nodup_append.mp (hp.symm.nodup ht.2.2.nodup)).2.2⟩

theorem tail (h : Separate x M (u::l) r) : Separate x M l r :=
  ⟨h.mid,fun i hi => h.left i (.tail _ hi),h.right,
    List.disjoint_left.mpr (fun _ hi => List.disjoint_left.mp h.apart (.tail _ hi))⟩

theorem upper (h : Separate x M l r) : high r < M :=
  (high_test (lt_trans h.mid.1 h.mid.2)).mpr (fun i hi => (h.right i hi).2)

theorem avoid_min (h : Separate x M l r) : Avoid (x :: r) ↔ Avoid r := by
  cases r with
  | nil => simp
  | cons v r =>
    rw [avoid_cons,and_iff_right_iff_imp]
    intro _ j k he hj
    exact (not_lt_of_ge (h.right _ (.tail _ (he.subset (.head _)))).1.le hj).elim

theorem split (h : Separate x M l r) :
    Avoid (l ++ x::r) ↔ Avoid l ∧ Avoid r ∧ high r < riseTop M l := by
  induction l with
  | nil => simp [h.avoid_min,h.upper,riseTop]
  | cons u l ih =>
    have hu := (h.left u (.head _)).1
    have hh := ih h.tail
    cases l with
    | nil =>
      have hs : Safe u x r := fun _ _ _ _ e _ => not_le_of_gt e hu.le
      simp [avoid_cons,hs,h.avoid_min,h.upper,riseTop]
    | cons v l =>
      have hv : v ∉ r := List.disjoint_left.mp h.apart (.tail _ (.head _))
      rw [List.cons_append,List.cons_append,avoid_cons,safe_cut hu hv,avoid_cons,riseTop]
      simp only [List.cons_append] at hh
      rw [hh]
      by_cases he : u < v
      · simp only [he,if_true,lt_min_iff,true_implies]
        exact ⟨fun ⟨⟨b,c⟩,d,e,f⟩ => ⟨⟨b,d⟩,e,c,f⟩,fun ⟨⟨b,d⟩,e,c,f⟩ => ⟨⟨b,c⟩,d,e,f⟩⟩
      · simp [he,and_assoc]

end Separate
end PoweredCatalan
