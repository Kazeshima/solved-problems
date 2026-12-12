import Ising.Series

/-!
A finite product identity. Regard two labels as adjacent when their
underlying bonds meet. The correction on a connected family D is
the difference of the two products on D. On mutually separated
families the corrections multiply. The recursion below avoids choosing
representatives for connected components.
-/
noncomputable section
namespace Ising

open Finset
open scoped Classical

structure Contact (A : Type*) where
  hit : A → A → Prop
  self : ∀ a, hit a a
  swap : ∀ {a b}, hit a b → hit b a

namespace Contact
variable {A R : Type*} [DecidableEq A] (K : Contact A)
  {D F G S T : Finset A}

def Apart (F G : Finset A) : Prop :=
  ∀ a ∈ F, ∀ b ∈ G, ¬ K.hit a b

def pieces (D : Finset A) := D.powerset.filter fun S => K.Apart S (D \ S)
variable {K}

theorem mem_pieces : S ∈ K.pieces D ↔ S ⊆ D ∧ K.Apart S (D \ S) := by
  simp only [pieces,mem_filter,mem_powerset]

@[simp] theorem full_piece (K : Contact A) (D : Finset A) : D ∈ K.pieces D := by
  simp [mem_pieces,Apart]
@[simp] theorem empty_piece (K : Contact A) (D : Finset A) : ∅ ∈ K.pieces D := by
  simp [mem_pieces,Apart]

omit [DecidableEq A] in
theorem Apart.rev (h : K.Apart F G) : K.Apart G F :=
  fun a ha b hb hab => h b hb a ha (K.swap hab)
omit [DecidableEq A] in
theorem Apart.disj (h : K.Apart F G) : Disjoint F G :=
  disjoint_left.mpr fun a ha hb => h a ha a hb (K.self a)
omit [DecidableEq A] in
theorem Apart.mono (h : K.Apart F G) (s : S ⊆ F) (t : T ⊆ G) : K.Apart S T :=
  fun a ha b hb => h a (s ha) b (t hb)

theorem piece_union (h : K.Apart F G) (s : S ∈ K.pieces F) (t : T ∈ K.pieces G) :
    S ∪ T ∈ K.pieces (F ∪ G) := by
  obtain ⟨sf,sp⟩ := mem_pieces.mp s
  obtain ⟨tg,tp⟩ := mem_pieces.mp t
  apply mem_pieces.mpr
  refine ⟨union_subset_union sf tg,?_⟩
  intro a ha b hb
  obtain ⟨hb0,hb1⟩ := mem_sdiff.mp hb
  rcases mem_union.mp ha with hs|ht <;> rcases mem_union.mp hb0 with bf|bg
  · exact sp a hs b (mem_sdiff.mpr ⟨bf,fun bs => hb1 (mem_union_left _ bs)⟩)
  · exact h a (sf hs) b bg
  · exact h.rev a (tg ht) b bf
  · exact tp a ht b (mem_sdiff.mpr ⟨bg,fun bt => hb1 (mem_union_right _ bt)⟩)

theorem piece_inter (h : S ∈ K.pieces D) (sub : F ⊆ D) :
    S ∩ F ∈ K.pieces F := by
  refine mem_pieces.mpr ⟨inter_subset_right, fun a ha b hb => ?_⟩
  have bf := (mem_sdiff.mp hb).1
  exact (mem_pieces.mp h).2 a (mem_inter.mp ha).1 b
    (mem_sdiff.mpr ⟨sub bf,fun bs => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨bs,bf⟩)⟩)

theorem union_inter_split (sub : D ⊆ F ∪ G) : (D ∩ F) ∪ (D ∩ G) = D := by
  ext x
  have h : x ∈ D → x ∈ F ∨ x ∈ G := fun hx => mem_union.mp (sub hx)
  simp only [mem_union,mem_inter]
  exact ⟨fun h0 => h0.elim And.left And.left, fun hx =>
    (h hx).elim (fun ha => Or.inl ⟨hx,ha⟩) (fun hb => Or.inr ⟨hx,hb⟩)⟩

theorem inter_union_split (h : K.Apart F G) (sf : S ⊆ F) (tg : T ⊆ G) :
    (S ∪ T) ∩ F = S := by
  ext x
  simp only [mem_inter,mem_union]
  exact ⟨fun h0 => h0.1.resolve_right (fun xt => disjoint_left.mp h.disj h0.2 (tg xt)),
    fun xs => ⟨Or.inl xs,sf xs⟩⟩

theorem split_sdiff (h : K.Apart F G) (sf : S ⊆ F) (tg : T ⊆ G) :
    (F ∪ G) \ (S ∪ T) = (F \ S) ∪ (G \ T) := by
  ext x
  simp only [mem_sdiff,mem_union,not_or]
  constructor
  · rintro ⟨xf|xg,xs,xt⟩
    · exact Or.inl ⟨xf,xs⟩
    · exact Or.inr ⟨xg,xt⟩
  · rintro (⟨xf,xs⟩ | ⟨xg,xt⟩)
    · exact ⟨Or.inl xf,xs,fun ht => disjoint_left.mp h.disj xf (tg ht)⟩
    · exact ⟨Or.inr xg,fun hs => disjoint_left.mp h.disj (sf hs) xg,xt⟩

variable [CommRing R] (K) (p m : A → R)

def correction (D : Finset A) : R :=
  D.strongInductionOn (p := fun _ => R) fun U ih =>
    (∏ a ∈ U, p a) -
    ∑ S ∈ ((K.pieces U).erase U).attach,
      ih S.val (Finset.ssubset_iff_subset_ne.mpr
        ⟨(mem_pieces.mp (mem_erase.mp S.property).2).1,(mem_erase.mp S.property).1⟩) *
        ∏ a ∈ U \ S.val, m a

theorem reconstruct (D : Finset A) :
    (∏ a ∈ D, p a) =
      ∑ S ∈ K.pieces D, K.correction p m S * ∏ a ∈ D \ S, m a := by
  let f (S : Finset A) := K.correction p m S * ∏ a ∈ D \ S, m a
  have he : K.correction p m D = (∏ a ∈ D, p a) - ∑ S ∈ (K.pieces D).erase D, f S := by
    conv => lhs; rw [correction, strongInductionOn_eq]
    conv => rhs; rw [← Finset.sum_attach]
    rfl
  change _ = ∑ S ∈ K.pieces D, f S
  rw [← add_sum_erase _ f (K.full_piece D)]
  have hd : f D = K.correction p m D := by simp [f]
  rw [hd,he,sub_add_cancel]

@[simp] theorem correction_empty : K.correction p m ∅ = 1 := by
  have h := K.reconstruct p m ∅
  have h0 : K.pieces ∅ = {∅} := by ext; simp [mem_pieces,Apart]
  simpa [h0] using h.symm

theorem correction_connected (D : Finset A) (hD : D ≠ ∅)
    (h : ∀ S ∈ K.pieces D, S = ∅ ∨ S = D) :
    K.correction p m D = (∏ a ∈ D, p a) - ∏ a ∈ D, m a := by
  have u := K.reconstruct p m D
  have h0 : K.pieces D = {D,∅} := by
    ext S
    constructor
    · intro hs
      rcases h S hs with rfl|rfl <;> simp
    · simp only [mem_insert, mem_singleton]
      rintro (rfl|rfl) <;> simp
  simp [h0,hD] at u
  rw [u,add_sub_cancel_right]

private theorem split_sum (h : K.Apart F G) :
    (∏ a ∈ F ∪ G, p a) =
      ∑ S ∈ K.pieces (F ∪ G), (K.correction p m (S ∩ F) * K.correction p m (S ∩ G)) *
        ∏ a ∈ (F ∪ G) \ S, m a := by
  rw [prod_union h.disj,K.reconstruct p m F,K.reconstruct p m G,Finset.sum_mul_sum,← Finset.sum_product']
  let f (z : Finset A × Finset A) := z.1 ∪ z.2
  let g (S : Finset A) := (S ∩ F,S ∩ G)
  refine Finset.sum_bij' (fun z _ => f z) (fun S _ => g S) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact piece_union h (mem_product.mp hz).1 (mem_product.mp hz).2
  · intro S hs
    exact mem_product.mpr ⟨piece_inter hs subset_union_left,piece_inter hs subset_union_right⟩
  · rintro ⟨S,T⟩ hz
    have sf := (mem_pieces.mp (mem_product.mp hz).1).1
    have tg := (mem_pieces.mp (mem_product.mp hz).2).1
    change ((S ∪ T) ∩ F,(S ∪ T) ∩ G) = _
    rw [inter_union_split h sf tg, union_comm, inter_union_split h.rev tg sf]
  · intro S hs; exact union_inter_split (mem_pieces.mp hs).1
  · rintro ⟨S,T⟩ hz
    have sf := (mem_pieces.mp (mem_product.mp hz).1).1
    have tg := (mem_pieces.mp (mem_product.mp hz).2).1
    dsimp only [f]
    dsimp only at sf tg
    rw [split_sdiff h sf tg, prod_union (h.mono sdiff_subset sdiff_subset).disj,
      inter_union_split h sf tg, union_comm S T, inter_union_split h.rev tg sf]
    ring

/-- Corrections factor across a separation, without choosing an order
of the connected components. -/
theorem correction_mul (h : K.Apart F G) :
    K.correction p m (F ∪ G) = K.correction p m F * K.correction p m G := by
  suffices hh : ∀ D, ∀ U T : Finset A, K.Apart U T → U ∪ T = D →
      K.correction p m D = K.correction p m U * K.correction p m T from hh _ _ _ h rfl
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rintro U T hUT rfl
    have he := (K.reconstruct p m (U ∪ T)).symm.trans (K.split_sum p m hUT)
    rw [← add_sum_erase _ _ (full_piece K (U ∪ T)),
        ← add_sum_erase _ (fun S => K.correction p m (S ∩ U) * K.correction p m (S ∩ T) *
          ∏ a ∈ (U ∪ T) \ S, m a) (full_piece K (U ∪ T))] at he
    have rest : (∑ S ∈ (K.pieces (U ∪ T)).erase (U ∪ T),
        K.correction p m S * ∏ a ∈ (U ∪ T) \ S, m a) =
      ∑ S ∈ (K.pieces (U ∪ T)).erase (U ∪ T),
        K.correction p m (S ∩ U) * K.correction p m (S ∩ T) *
          ∏ a ∈ (U ∪ T) \ S, m a := by
      refine Finset.sum_congr rfl fun S hs => ?_
      obtain ⟨hne,hp⟩ := mem_erase.mp hs
      have sub := (mem_pieces.mp hp).1
      rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hne⟩) (S ∩ U) (S ∩ T)
        (hUT.mono inter_subset_right inter_subset_right) (union_inter_split sub)]
    rw [rest] at he
    have final := add_right_cancel he
    simpa [inter_eq_right.mpr (subset_union_left : U ⊆ U ∪ T),
      inter_eq_right.mpr (subset_union_right : T ⊆ U ∪ T)] using final

/-- Edges outside the vertex set of a correction. -/
def far (F S : Finset A) := F.filter fun a => ∀ x ∈ S, ¬ K.hit x a

omit [DecidableEq A] in
theorem mem_far {a : A} : a ∈ K.far F S ↔ a ∈ F ∧ ∀ x ∈ S, ¬ K.hit x a := by
  simp only [far,mem_filter]

omit [DecidableEq A] in
theorem far_sub (F S : Finset A) : K.far F S ⊆ F := filter_subset _ _

omit [DecidableEq A] in
theorem apart_far (F S : Finset A) : K.Apart S (K.far F S) :=
  fun a ha _ hb => (K.mem_far.mp hb).2 a ha

omit [DecidableEq A] in
@[simp] theorem far_empty (F : Finset A) : K.far F ∅ = F := by ext; simp [mem_far]

theorem far_of_piece (hD : D ⊆ F) (hS : S ∈ K.pieces D) :
    S ⊆ F ∧ D \ S ⊆ K.far F S := by
  obtain ⟨sub,ap⟩ := mem_pieces.mp hS
  exact ⟨sub.trans hD, fun _ h => K.mem_far.mpr
    ⟨hD (mem_sdiff.mp h).1,fun x hx => ap x hx _ h⟩⟩

theorem piece_of_far (hs : S ⊆ F) (ht : T ⊆ K.far F S) :
    S ∪ T ⊆ F ∧ S ∈ K.pieces (S ∪ T) := by
  refine ⟨union_subset hs (ht.trans (K.far_sub _ _)), mem_pieces.mpr
    ⟨subset_union_left,fun a ha b hb => ?_⟩⟩
  have bt : b ∈ T := (mem_union.mp (mem_sdiff.mp hb).1).resolve_left (mem_sdiff.mp hb).2
  exact (K.mem_far.mp (ht bt)).2 a ha

private theorem far_split (ht : T ⊆ K.far F S) :
    (F \ (S ∪ T)) = (F \ (S ∪ K.far F S)) ∪ (K.far F S \ T) := by
  ext a
  simp only [mem_sdiff,mem_union,not_or]
  constructor
  · rintro ⟨hf,ha,hb⟩
    by_cases hz : a ∈ K.far F S
    · exact Or.inr ⟨hz,hb⟩
    · exact Or.inl ⟨hf,ha,hz⟩
  · rintro (⟨hf,ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨hf,ha,fun h => hb (ht h)⟩
    exact ⟨K.far_sub _ _ ha,fun h => disjoint_left.mp (K.apart_far F S).disj h ha,hb⟩

/-- After summing all active sets, a correction on S leaves the
second system on the edges that are disjoint from S. -/
theorem expand (F : Finset A) (b : A → R) :
    (∏ a ∈ F, (p a + b a)) =
      ∑ S ∈ F.powerset, K.correction p m S * (∏ a ∈ F \ (S ∪ K.far F S), b a) *
        ∏ a ∈ K.far F S, (m a + b a) := by
  conv => lhs; rw [prod_add]
  conv =>
    lhs; arg 2; ext D; rw [K.reconstruct p m D,Finset.sum_mul]
  conv =>
    rhs; arg 2; ext S; rw [prod_add,Finset.mul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => ⟨z.2,z.1 \ z.2⟩)
    (fun z _ => ⟨z.1 ∪ z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D,S⟩ h
    obtain ⟨hd,hs⟩ := mem_sigma.mp h
    obtain ⟨a,b⟩ := K.far_of_piece (mem_powerset.mp hd) hs
    exact mem_sigma.mpr ⟨mem_powerset.mpr a,mem_powerset.mpr b⟩
  · rintro ⟨S,T⟩ h
    obtain ⟨hs,ht⟩ := mem_sigma.mp h
    obtain ⟨a,b⟩ := K.piece_of_far (mem_powerset.mp hs) (mem_powerset.mp ht)
    exact mem_sigma.mpr ⟨mem_powerset.mpr a,b⟩
  · rintro ⟨D,S⟩ h
    have hs : S ⊆ D := (mem_pieces.mp (mem_sigma.mp h).2).1
    dsimp only
    rw [union_sdiff_of_subset hs]
  · rintro ⟨S,T⟩ h
    have ht : T ⊆ K.far F S := mem_powerset.mp (mem_sigma.mp h).2
    have hd := ((K.apart_far F S).mono (Finset.Subset.refl S) ht).disj
    dsimp only
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]
  · rintro ⟨D,S⟩ h
    obtain ⟨hd,hs⟩ := mem_sigma.mp h
    obtain ⟨_,h2⟩ := K.far_of_piece (mem_powerset.mp hd) hs
    have ex : F \ D = (F \ (S ∪ K.far F S)) ∪ (K.far F S \ (D \ S)) := by
      have hh := K.far_split h2
      rw [union_sdiff_of_subset (mem_pieces.mp hs).1] at hh
      exact hh
    have dj : Disjoint (F \ (S ∪ K.far F S)) (K.far F S \ (D \ S)) :=
      disjoint_left.mpr fun _ hl hr => (mem_sdiff.mp hl).2 (mem_union_right _ (mem_sdiff.mp hr).1)
    dsimp only
    rw [ex, prod_union dj]
    ring
end Contact
end Ising
