import LastEntry.Vincular

/-! A weakly decreasing block above x has one constant upper bound.
Splitting off a leading maximum gives the elementary multiset number. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset
open scoped Classical

variable {a x k n : ℕ} {w : Word}

theorem flat_bound (hd : w.Pairwise (· ≥ ·)) :
    Bound k w ↔ ∀ i ∈ w, i ≤ k := by
  constructor
  · intro h
    cases w with
    | nil => simp
    | cons a w =>
      rw [Bound] at h
      rw [List.pairwise_cons] at hd
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.1
      · exact (hd.1 i hi).trans h.1
  · clear hd
    induction w generalizing k with
    | nil => simp [Bound]
    | cons a w ih =>
      intro h
      rw [Bound]
      exact ⟨h a (.head _), ih (fun i hi => (h i (.tail _ hi)).trans (Nat.le_succ _))⟩

def drops (x k n : ℕ) :=
  (box (x+1+k) n).filter fun w => Above x w ∧ w.Pairwise (· ≥ ·)

theorem mem_drops : w ∈ drops x k n ↔ w.length = n ∧
    Above x w ∧ w.Pairwise (· ≥ ·) ∧ ∀ i ∈ w, i ≤ x+1+k := by
  simp only [drops,mem_filter,mem_box]
  exact ⟨fun ⟨⟨hl,hb⟩,ha,hd⟩ => ⟨hl,ha,hd,(flat_bound hd).mp hb⟩,
    fun ⟨hl,ha,hd,hm⟩ => ⟨⟨hl,(flat_bound hd).mpr hm⟩,ha,hd⟩⟩

theorem drops_succ : drops x k (n+1) =
    (if k = 0 then ∅ else drops x (k-1) (n+1)) ∪
      (drops x k n).image (fun w => (x+1+k)::w) := by
  ext u
  rw [mem_union,mem_image,mem_drops]
  constructor
  · rintro ⟨hl,ha,hd,hm⟩
    cases u with
    | nil => simp at hl
    | cons a w =>
      by_cases h : a = x+1+k
      · subst a
        exact .inr ⟨w,mem_drops.mpr ⟨Nat.succ.inj hl,fun i hi => ha i (.tail _ hi),
          (List.pairwise_cons.mp hd).2,fun i hi => hm i (.tail _ hi)⟩,rfl⟩
      · left
        have hg := ha a (.head _)
        have hh := hm a (.head _)
        rw [if_neg (by omega),mem_drops]
        refine ⟨hl,ha,hd,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := (List.pairwise_cons.mp hd).1 i hi; omega
  · rintro (h|⟨w,hw,rfl⟩)
    · split_ifs at h
      · simp at h
      obtain ⟨hl,ha,hd,hm⟩ := mem_drops.mp h
      exact ⟨hl,ha,hd,fun i hi => (hm i hi).trans (by omega)⟩
    · obtain ⟨hl,ha,hd,hm⟩ := mem_drops.mp hw
      refine ⟨by rw [List.length_cons,hl],?_,List.pairwise_cons.mpr ⟨hm,hd⟩,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact ha i hi
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · exact hm i hi

theorem drops_card (x k n : ℕ) : (drops x k n).card = (n+k).choose k := by
  induction n generalizing k with
  | zero =>
    have he : drops x k 0 = {[]} := by
      ext w
      rw [mem_drops,mem_singleton,List.length_eq_zero_iff]
      exact ⟨And.left,fun h => by simp [h,Above]⟩
    simp [he]
  | succ n ih =>
    induction k with
    | zero =>
      rw [drops_succ,if_pos rfl,empty_union,card_image_of_injective _
        (fun _ _ h => (List.cons.inj h).2),ih]
      simp
    | succ k hk =>
      rw [drops_succ,if_neg (by omega),Nat.succ_sub_one,card_union_of_disjoint,
        card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),hk,ih]
      · rw [show n+1+k = n+(k+1) by omega,show n+1+(k+1) = n+(k+1)+1 by omega,
          Nat.choose_succ_succ]
      · rw [disjoint_left]
        rintro _ hw hv
        obtain ⟨w,_,rfl⟩ := mem_image.mp hv
        have := (mem_drops.mp hw).2.2.2 _ (.head _)
        omega

end LastEntry
