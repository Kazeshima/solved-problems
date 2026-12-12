import SemiBaxter.Edges

/-! Legal gaps, including the free gap at one end. -/

namespace SemiBaxter
open Side

def Legal (f : Family) (s : Side) (l r : Word) : Prop :=
  match s with
  | after => ∀ a x, l = a ++ [x] → active f a x r
  | before => ∀ y b, r = y :: b → active f l y b

variable {f : Family} {s : Side} {l r : Word} {z : ℕ}

theorem Legal.across (h : Legal f s l r) : Across f s l r := by
  rintro a x y b rfl rfl bad
  cases s with
  | after =>
    exact ((show Witness f a x y b from bad).mono (fun _ hz => hz)
      (List.Sublist.cons y (.refl b))).inactive (h a x rfl)
  | before =>
    exact ((show Witness f a y x b from bad).mono (fun _ => List.mem_append_left [x])
      (.refl b)).inactive (h y b rfl)

theorem legal_edges (h : Extreme f z (l ++ r)) :
    ((∀ y b, r = y :: b → ¬ violation f s l z y b) ∧
     (∀ a x, l = a ++ [x] → ¬ violation f s a x z r)) ↔ Legal f s l r := by
  have left : ∀ a x, l = a ++ [x] → Extreme f z (a ++ r) := by
    rintro a x rfl
    simp only [extreme_append] at h ⊢
    exact ⟨h.1.1,h.2⟩
  have right : ∀ y b, r = y :: b → Extreme f z (l ++ b) := by
    rintro y b rfl
    simp only [extreme_append, extreme_cons] at h ⊢
    exact ⟨h.1,h.2.2⟩
  cases s with
  | after =>
    constructor
    · exact fun hg a x ha => (extreme_witness (left a x ha)).mp (hg.2 a x ha)
    · exact fun hg => ⟨fun y b hb => extreme_safe (right y b hb),
        fun a x ha => (extreme_witness (left a x ha)).mpr (hg a x ha)⟩
  | before =>
    constructor
    · exact fun hg y b hb => (extreme_witness (right y b hb)).mp (hg.1 y b hb)
    · exact fun hg => ⟨fun y b hb => (extreme_witness (right y b hb)).mpr (hg y b hb),
        fun a x ha => extreme_safe (left a x ha)⟩

theorem insert_iff (h : Extreme f z (l ++ r)) :
    Avoid f s (l ++ z :: r) ↔ Avoid f s (l ++ r) ∧ Legal f s l r := by
  rw [avoid_append, inside_left (extreme_append.mp h).1, inside_cons,
    inside_right (extreme_append.mp h).2, across_cons, and_assoc, legal_edges h,
    avoid_append]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b,c.across⟩,c⟩, fun ⟨⟨a,b,_⟩,c⟩ => ⟨a,b,c⟩⟩

@[simp] theorem legal_after_nil : Legal f after [] r := by
  simp [Legal]

@[simp] theorem legal_before_nil : Legal f before l [] := by
  simp [Legal]

@[simp] theorem legal_after {x : ℕ} : Legal f after (l ++ [x]) r ↔ active f l x r := by
  refine ⟨fun h => h l x rfl, ?_⟩
  intro act a y he
  obtain ⟨rfl,rfl⟩ : l = a ∧ x = y := by
    have := List.append_inj_right' he (by simp)
    exact ⟨List.append_inj_left' he (by simp), (List.cons.inj this).1⟩
  exact act

@[simp] theorem legal_before {x : ℕ} : Legal f before l (x :: r) ↔ active f l x r := by
  refine ⟨fun h => h x r rfl, ?_⟩
  intro act y b he
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  exact act

end SemiBaxter
