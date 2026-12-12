import SemiBaxter.Children

/-!
Insert the letters of a sorted input from right to left. At each level
every avoider appears, and deletion of the last extremum gives its
unique parent. All statements allow a nonconsecutive alphabet.
-/

noncomputable section
namespace SemiBaxter
open Family Side

def SortedFor (f : Family) (w : Word) : Prop := w.Pairwise (high f)

def grow (f : Family) (s : Side) : Word → List Word
  | [] => [[]]
  | z :: w => (grow f s w).flatMap (children f s z)

variable {f : Family} {s : Side} {p w v : Word} {z : ℕ}

theorem SortedFor.step : SortedFor f (z :: w) ↔ Extreme f z w ∧ SortedFor f w :=
  List.pairwise_cons

theorem SortedFor.nodup (h : SortedFor f w) : w.Nodup := by
  apply List.Pairwise.imp _ h
  intro x y he
  intro heq
  subst y
  cases f <;> simp [high] at he

theorem Extreme.perm (h : Extreme f z w) (hp : v.Perm w) : Extreme f z v :=
  fun x hx => h x (hp.mem_iff.mp hx)

@[simp] theorem avoid_nil (f : Family) (s : Side) : Avoid f s [] := by
  rintro a x y b hw
  simp at hw

theorem grow_mem (hw : SortedFor f w) :
    v ∈ grow f s w ↔ v.Perm w ∧ Avoid f s v := by
  induction w generalizing v with
  | nil =>
    rw [grow, List.mem_singleton]
    exact ⟨fun he => by rw [he]; exact ⟨.refl _,avoid_nil _ _⟩, fun h => h.1.eq_nil⟩
  | cons z w ih =>
    obtain ⟨hz,hs⟩ := SortedFor.step.mp hw
    rw [grow, List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,hv⟩
      obtain ⟨l,r,rfl,hg,rfl⟩ := child_mem.mp hv
      obtain ⟨hp,ha⟩ := (ih hs).mp hu
      exact ⟨List.perm_middle.trans (hp.cons z),
        (insert_iff (hz.perm hp)).mpr ⟨ha,hg⟩⟩
    · rintro ⟨hp,ha⟩
      have hmem : z ∈ v := hp.mem_iff.mpr (.head _)
      obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hmem
      have hp' : (l ++ r).Perm w := (List.perm_middle.symm.trans hp).cons_inv
      obtain ⟨ha',hg⟩ := (insert_iff (hz.perm hp')).mp ha
      exact ⟨l ++ r,(ih hs).mpr ⟨hp',ha'⟩,child_mem.mpr ⟨l,r,rfl,hg,rfl⟩⟩

theorem grow_nodup (s : Side) (hw : SortedFor f w) : (grow f s w).Nodup := by
  induction w with
  | nil => simp [grow]
  | cons z w ih =>
    obtain ⟨hz,hs⟩ := SortedFor.step.mp hw
    have ext : ∀ a ∈ grow f s w, Extreme f z a :=
      fun a ha => hz.perm ((grow_mem hs).mp ha).1
    rw [grow, List.nodup_flatMap]
    refine ⟨fun a ha => children_nodup (ext a ha) s, ?_⟩
    apply List.Pairwise.imp_of_mem _ (ih hs)
    intro a b ha hb hne u hua hub
    exact hne ((erase_child hua (ext a ha).fresh).symm.trans (erase_child hub (ext b hb).fresh))

def layer {α : Type} (next : α → List α) (a : α) : ℕ → List α
  | 0 => [a]
  | n + 1 => (layer next a n).flatMap next

theorem flatMap_eq {α β : Type} (l : List α) {g h : α → List β}
    (hh : ∀ x ∈ l, g x = h x) : l.flatMap g = l.flatMap h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, hh x (.head _),
      ih (fun y hy => hh y (.tail _ hy))]

theorem grow_layer (s : Side) (hw : SortedFor f w) :
    (grow f s w).map (tape f) = layer (nextBits f) [] w.length := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨hz,hs⟩ := SortedFor.step.mp hw
    rw [grow, List.map_flatMap, List.length_cons, layer, ← ih hs, List.flatMap_map]
    apply flatMap_eq
    intro u hu
    have hp := ((grow_mem hs).mp hu).1
    exact children_track s (hp.symm.nodup hs.nodup) (hz.perm hp)

end SemiBaxter
