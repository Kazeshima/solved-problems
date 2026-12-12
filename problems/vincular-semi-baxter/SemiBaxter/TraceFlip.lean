import SemiBaxter.TraceRises

/-!
Sorting disjoint intervals does not disturb an overlapping pair of
rises. Reversing the run sequence reverses the order of every such pair.
-/

noncomputable section
namespace SemiBaxter.Trace

def place (e f : Edge) (w : Blocks) : Prop := [e,f].Sublist (w.flatMap rises)

variable {a b : Word} {w u : Blocks} {e f : Edge}

theorem mem_congr (hp : u.Perm w) : e ∈ u.flatMap rises ↔ e ∈ w.flatMap rises := by
  simp only [List.mem_flatMap, hp.mem_iff]

theorem place_cons (a : Word) (w : Blocks) :
    place e f (a :: w) ↔ [e,f].Sublist (rises a) ∨
      (e ∈ rises a ∧ f ∈ w.flatMap rises) ∨ place e f w := by
  rw [place,List.flatMap_cons,subpair_split,place]

theorem place_swap (h : overlap e f) (hab : separate a b) (w : Blocks) :
    place e f (a :: b :: w) ↔ place e f (b :: a :: w) := by
  have hh : [e,f].Sublist (rises a ++ rises b) ↔ [e,f].Sublist (rises b ++ rises a) := by
    have hu : ¬ (e ∈ rises a ∧ f ∈ rises b) := fun g => h.blocked hab g.1 g.2
    have hv : ¬ (e ∈ rises b ∧ f ∈ rises a) := fun g => h.symm.blocked hab g.2 g.1
    rw [subpair_split, subpair_split]
    simp only [hu,hv,false_or,or_comm]
  have hm : e ∈ rises a ++ rises b ↔ e ∈ rises b ++ rises a := by
    rw [List.mem_append,List.mem_append,or_comm]
  simp only [place,List.flatMap_cons,← List.append_assoc]
  rw [subpair_split, subpair_split (l := rises b ++ rises a),hh,hm]

theorem place_bubble (h : overlap e f) (a : Word) (w : Blocks) :
    place e f (bubble separate a w) ↔ place e f (a :: w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [bubble]
    split
    next hab =>
      rw [place_swap h hab, place_cons b, place_cons b, ih, mem_congr (bubble_perm separate a w)]
    next => rfl

theorem place_normalize (h : overlap e f) (w : Blocks) :
    place e f (normalize separate w) ↔ place e f w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [normalize, place_bubble h, place_cons, place_cons, ih,
      mem_congr (normalize_perm separate w)]

theorem place_reverse (h : overlap e f) (hv : Valid w) :
    place e f w.reverse ↔ place f e w := by
  induction w with
  | nil => simp [place]
  | cons a w ih =>
    rw [valid_cons] at hv
    have hh : place e f (a :: w).reverse ↔
        place e f w.reverse ∨ (e ∈ w.reverse.flatMap rises ∧ f ∈ rises a) := by
      rw [place,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
        subpair_split]
      simp only [h.distinct hv.1, or_false, place]
    rw [hh, ih hv.2, mem_congr (List.reverse_perm _), place_cons]
    simp only [h.symm.distinct hv.1,false_or,or_comm,and_comm]

def flip (w : Word) : Word :=
  (normalize separate (runs w).reverse).flatten

theorem permuted_runs (v : Word) :
    (normalize separate (runs v).reverse).Perm (runs v) :=
  (normalize_perm _ _).trans (List.reverse_perm _)

theorem flip_valid (v : Word) : Valid (normalize separate (runs v).reverse) :=
  fun a ha => runs_valid v a ((permuted_runs v).mem_iff.mp ha)

theorem runs_flip (v : Word) : runs (flip v) = normalize separate (runs v).reverse :=
  recover (flip_valid v) (normalize_normal sep_strict _)

theorem flip_perm (v : Word) : (flip v).Perm v := by
  have hh := (permuted_runs v).flatten
  rw [flatten_runs] at hh
  exact hh

theorem involution (v : Word) : flip (flip v) = v := by
  rw [flip, runs_flip, reverse_involution sep_strict (runs_normal v), flatten_runs]

theorem reverse_overlap (h : overlap e f) (v : Word) :
    [e,f].Sublist (rises (flip v)) ↔ [f,e].Sublist (rises v) := by
  rw [← rises_runs (flip v), runs_flip, ← rises_runs v]
  exact (place_normalize h _).trans (place_reverse h (runs_valid v))

end SemiBaxter.Trace
