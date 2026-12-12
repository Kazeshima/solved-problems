import Dyadic.Paths

/-! The canonical grouping into cross-shaped families at dyadic checkpoints. -/

namespace Sieve

/-- All four arms and all scales at a fixed node of the dissection. -/
def cross (r : ℕ) (u : List Dir) : Set Box :=
  {a | ∃ d i, u.length+i < r ∧ locate true r u d i = a}

def level (r m : ℕ) : Set (Set Box) := cross r '' words m
def clusters (r : ℕ) : Set (Set Box) := cross r '' paths r

theorem cross_range (r : ℕ) (u : List Dir) :
    cross r u = Set.range (fun p : Dir × Fin (r-u.length) => locate true r u p.1 p.2.val) := by
  ext a
  constructor
  · rintro ⟨d,i,h,hf⟩
    exact ⟨(d,⟨i,by omega⟩),hf⟩
  · rintro ⟨⟨d,i⟩,hf⟩
    exact ⟨d,i.val,by omega,hf⟩

theorem cross_size (r : ℕ) (u : List Dir) :
    (cross r u).Finite ∧ (cross r u).ncard = 4*(r-u.length) := by
  rw [cross_range]
  refine ⟨by rw [← Set.image_univ]; exact Set.finite_univ.image _, ?_⟩
  rw [range_card, Fintype.card_prod, dir_card, Fintype.card_fin]
  rintro ⟨d,i⟩ ⟨e,j⟩ he
  change locate true r u d i.val = locate true r u e j.val at he
  obtain ⟨_,rfl,hij⟩ := locate_inj (by omega) (by omega) he
  rw [Fin.ext hij]

theorem same_node {r : ℕ} {u v : List Dir} {a : Box}
    (hu : a ∈ cross r u) (hv : a ∈ cross r v) : u = v := by
  obtain ⟨d,i,h₁,rfl⟩ := hu
  obtain ⟨e,j,h₂,he⟩ := hv
  exact (locate_inj h₁ h₂ he.symm).1

theorem cross_inj (r : ℕ) : Set.InjOn (cross r) (paths r) := by
  intro u hu v _ he
  have hh : locate true r u .E 0 ∈ cross r u := ⟨.E,0,hu,rfl⟩
  exact same_node hh (he ▸ hh)

theorem cross_disjoint (r : ℕ) : (clusters r).PairwiseDisjoint id := by
  rw [Set.pairwiseDisjoint_iff]
  rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩ ⟨a,hu,hv⟩
  rw [same_node hu hv]

theorem cross_partition (r : ℕ) (a : Box) :
    Face (2*2^r) a ↔ ∃ z ∈ clusters r, a ∈ z := by
  rw [dyadic_exact]
  constructor
  · rintro ⟨u,d,i,h,hf⟩
    exact ⟨_,⟨u,show u.length < r from by omega,rfl⟩,d,i,h,hf⟩
  · rintro ⟨_,⟨u,_,rfl⟩,d,i,h,hf⟩
    exact ⟨u,d,i,h,hf⟩

theorem level_count {r m : ℕ} (hm : m < r) :
    (level r m).ncard = 4^m ∧ ∀ z ∈ level r m, z.ncard = 4*(r-m) := by
  constructor
  · rw [level, (Set.ncard_image_iff (words_finite m)).mpr, words_card]
    exact (cross_inj r).mono fun u hu => lt_of_eq_of_lt (show u.length = m from hu) hm
  · rintro _ ⟨u,hu,rfl⟩
    rw [(cross_size r u).2, show u.length = m from hu]

theorem cluster_count (r : ℕ) :
    (clusters r).Finite ∧ 3*(clusters r).ncard + 1 = 4^r := by
  refine ⟨(paths_info r).1.image _, ?_⟩
  rw [clusters, (Set.ncard_image_iff (paths_info r).1).mpr (cross_inj r)]
  exact (paths_info r).2

end Sieve
