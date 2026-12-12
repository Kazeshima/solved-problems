import StableMatching.JointProfile

/-!
Input primeness of an exactly prescribed diagonal family is equivalent
to having a spare label. If all labels belong to proper clusters, the
maximal such clusters form an input-independent partition.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Forest
variable {n : ℕ} {I : Market n} {F : Family n} {s : Agent n}

theorem input_iff_spare (h : Tree F)
    (hex : ∀ A B, I.Block A B ↔ A = B ∧ A ∈ F) :
    I.InputPrime ↔ ∃ s, Spare F s := by
  constructor
  · intro hp
    by_contra hn
    have cover (i : Agent n) : ∃ C ∈ F, i ∈ C ∧ C ≠ univ ∧
        ∀ D ∈ F, i ∈ D → D ≠ univ → D.card ≤ C.card := by
      let G := F.filter fun C => i ∈ C ∧ C ≠ univ
      have hne : G.Nonempty := by
        by_contra hnone
        refine hn ⟨i,?_⟩
        intro C hc hi
        by_contra hnu
        exact hnone ⟨C,mem_filter.mpr ⟨hc,hi,hnu⟩⟩
      obtain ⟨C,hc,hmax⟩ := exists_max_image G card hne
      obtain ⟨hf,hi,hnu⟩ := mem_filter.mp hc
      exact ⟨C,hf,hi,hnu,fun D hd hid hnd => hmax D (mem_filter.mpr ⟨hd,hid,hnd⟩)⟩
    let C := fun i => Classical.choose (cover i)
    have spec (i : Agent n) : C i ∈ F ∧ i ∈ C i ∧ C i ≠ univ ∧
        ∀ D ∈ F, i ∈ D → D ≠ univ → D.card ≤ (C i).card :=
      Classical.choose_spec (cover i)
    have same {i j p : Agent n} (hi : p ∈ C i) (hj : p ∈ C j) : C i = C j := by
      obtain ⟨hfi,hii,hni,hmi⟩ := spec i
      obtain ⟨hfj,hjj,hnj,hmj⟩ := spec j
      rcases h.nested _ hfi _ hfj _ hi hj with hij | hji
      · exact eq_of_subset_of_card_le hij (hmi _ hfj (hij hii) hnj)
      · exact (eq_of_subset_of_card_le hji (hmj _ hfi (hji hjj) hni)).symm
    let P := fun i => (C i).min' ⟨i,(spec i).2.1⟩
    have hm (i : Agent n) : P i ∈ C i := min'_mem _ _
    have hgroup (i : Agent n) : Market.group P (P i) = C i := by
      ext j
      rw [Market.mem_group]
      constructor
      · intro he
        have hji := same (hm j) (show P j ∈ C i by rw [he]; exact hm i)
        exact hji ▸ (spec j).2.1
      · intro hj
        have he := same (spec j).2.1 hj
        exact le_antisymm (min'_le _ _ (he.symm ▸ hm i)) (min'_le _ _ (he ▸ hm j))
    have part : I.Partition P P := by
      intro i
      rw [hgroup]
      exact (hex _ _).mpr ⟨rfl,(spec i).1⟩
    obtain ⟨i,_⟩ := h.nonempty _ h.root
    apply (spec i).2.2.1
    rw [← hgroup i]
    exact eq_univ_of_forall (fun j => Market.mem_group.mpr (hp P P part j i))
  · rintro ⟨s,hs⟩ P R part p q
    obtain ⟨_,hC⟩ := (hex _ _).mp (part s)
    have he := hs _ hC (Market.mem_group.mpr rfl)
    have hall (i : Agent n) : P i = P s :=
      Market.mem_group.mp (show i ∈ Market.group P (P s) by rw [he]; exact mem_univ _)
    exact (hall p).trans (hall q).symm

/-- At size two a doubly prime profile always has a singleton block. -/
theorem singleton_two {J : Market 2} (hp : J.DoublyPrime) :
    ∃ i j, J.Block {i} {j} := by
  obtain ⟨T,ht⟩ := J.terminal_exists
  have hf := ht.floor hp.2 (by decide)
  have hc : (J.first.image Prod.snd).card < 2 := by
    by_contra hn
    have hfull : J.first.image Prod.snd = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa using le_of_not_gt hn)
    have hstop : J.Terminal J.first := by
      apply (Market.first_reach (I := J) (Subset.refl _)).terminal_of_covered
      intro r
      exact mem_image.mp (show r ∈ J.first.image Prod.snd by rw [hfull]; exact mem_univ _)
    rw [ht.unique hstop,Market.first_card] at hf
    omega
  have hpos : 0 < (J.first.image Prod.snd).card := by
    obtain ⟨e,he,_⟩ := J.first_one 0
    exact card_pos.mpr ⟨e.2,mem_image_of_mem _ he⟩
  obtain ⟨j,hj⟩ := card_eq_one.mp
    (show (J.first.image Prod.snd).card = 1 by omega)
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset (Agent 2))
    (fun p => J.keep (p,j)) ⟨0,mem_univ _⟩
  obtain ⟨e,he,hep⟩ := J.first_one i
  have her : e.2 = j := mem_singleton.mp (show e.2 ∈ ({j} : Finset (Agent 2)) by
    rw [←hj]; exact mem_image_of_mem _ he)
  have hij : (i,j) ∈ J.first := (show e = (i,j) from Prod.ext hep her) ▸ he
  refine ⟨i,j,singleton_nonempty _,by simp,?_,?_⟩
  · intro p hp r hr a ha
    obtain rfl := mem_singleton.mp hp
    obtain rfl := mem_singleton.mp hr
    exact (Market.first_earlier hij (show (p,r).1 = (p,a).1 from rfl)
      (by intro h; exact ha (mem_singleton.mpr (congrArg Prod.snd h.symm)))).2
  · intro r hr p hp a ha
    obtain rfl := mem_singleton.mp hp
    obtain rfl := mem_singleton.mp hr
    exact lt_of_le_of_ne (hmax _ (mem_univ a)) (fun heq =>
      ha (mem_singleton.mpr (congrArg Prod.fst (J.keep_inj (show (a,r).2 = (p,r).2 from rfl) heq))))

end StableMatching.Forest
