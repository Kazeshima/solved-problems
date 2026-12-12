import StableMatching.Blocks

/-!
Every labelled laminar family of nonempty subsets containing the whole
agent set is the exact block family of a strict complete market. Ties in
the number of shared clusters are broken by cyclic distance, with self
first for proposers and self last for receivers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Forest

abbrev Family (n : ℕ) := Finset (Finset (Agent n))

variable {n : ℕ} {F : Family n} {A B C : Finset (Agent n)} {i j k : Agent n}

structure Tree (F : Family n) : Prop where
  root : univ ∈ F
  nonempty : ∀ A ∈ F, A.Nonempty
  nested : ∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → A ⊆ B ∨ B ⊆ A

private def common (F : Family n) (i j : Agent n) :=
  F.filter fun C => i ∈ C ∧ j ∈ C

private def count (F : Family n) (i j : Agent n) := (common F i j).card

private def offset (i j : Agent n) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else n + j.val - i.val

private def distance (i j : Agent n) : ℕ :=
  if i.val < j.val then j.val - i.val else n + j.val - i.val

private theorem offset_bound (i j : Agent n) : offset i j < n := by
  unfold offset
  split <;> omega

private theorem distance_bound (i j : Agent n) : distance i j ≤ n := by
  unfold distance
  split <;> omega

private theorem offset_pos (h : i ≠ j) : 0 < offset i j := by
  have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
  unfold offset
  split <;> omega

private theorem offset_inj (h : offset i j = offset i k) : j = k := by
  unfold offset at h
  apply Fin.ext
  split_ifs at h <;> omega

private theorem distance_inj (h : distance i j = distance i k) : j = k := by
  unfold distance at h
  apply Fin.ext
  split_ifs at h <;> omega

private theorem pack_lt {a b x y : ℕ} (h : a < b) (hx : x ≤ n) :
    a*(n+1)+x < b*(n+1)+y := by
  have hh := Nat.mul_le_mul_right (n+1) (show a+1 ≤ b from h)
  rw [Nat.succ_mul] at hh
  omega

private theorem pack_eq {a b x y : ℕ} (hx : x ≤ n) (hy : y ≤ n)
    (he : a*(n+1)+x = b*(n+1)+y) : x = y := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((pack_lt h hx).ne he)
  · subst b; omega
  · exact False.elim ((pack_lt h hy).ne he.symm)

def profile (F : Family n) : Market n where
  ask e := (F.card - count F e.1 e.2)*(n+1) + offset e.1 e.2
  keep e := count F e.2 e.1*(n+1) + (n - distance e.2 e.1)
  ask_inj := by
    rintro ⟨i,j⟩ ⟨k,l⟩ (he : i = k) h
    subst k
    exact Prod.ext rfl (offset_inj (pack_eq (offset_bound i j).le (offset_bound i l).le h))
  keep_inj := by
    rintro ⟨j,i⟩ ⟨l,k⟩ (he : i = k) h
    subst k
    have := pack_eq (Nat.sub_le n (distance i j)) (Nat.sub_le n (distance i l)) h
    have h1 := distance_bound i j
    have h2 := distance_bound i l
    exact Prod.ext (distance_inj (show distance i j = distance i l by omega)) rfl

private theorem count_le (F : Family n) (i j : Agent n) : count F i j ≤ F.card :=
  card_le_card (filter_subset _ _)

/-- Membership of i,j in a common cluster excluding k gives a strict
advantage in the shared-cluster count. -/
private theorem Tree.advantage (h : Tree F) (hc : C ∈ F)
    (hi : i ∈ C) (hj : j ∈ C) (hk : k ∉ C) :
    count F i k < count F i j := by
  apply card_lt_card
  constructor
  · intro Y hy
    obtain ⟨hyf, hiy, hky⟩ := mem_filter.mp hy
    rcases h.nested C hc Y hyf i hi hiy with hcy | hyc
    · exact mem_filter.mpr ⟨hyf,hiy,hcy hj⟩
    · exact False.elim (hk (hyc hky))
  · intro hsub
    exact hk (mem_filter.mp (hsub (mem_filter.mpr ⟨hc,hi,hj⟩))).2.2

theorem ask_self (F : Family n) (h : i ≠ j) :
    (profile F).ask (i,i) < (profile F).ask (i,j) := by
  have hc : count F i j ≤ count F i i := by
    apply card_le_card
    intro Y hy
    obtain ⟨hyf,hiy,_⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyf,hiy,hiy⟩
  have he := Nat.mul_le_mul_right (n+1) (show F.card - count F i i ≤ F.card - count F i j by omega)
  have ho : offset i i = 0 := by simp [offset]
  have hp := offset_pos h
  change (F.card - count F i i)*(n+1) + offset i i <
    (F.card - count F i j)*(n+1) + offset i j
  omega

theorem Tree.block (h : Tree F) (hc : C ∈ F) : (profile F).Block C C := by
  refine ⟨h.nonempty C hc, rfl, ?_, ?_⟩
  · intro p hp r hr s hs
    have ha := h.advantage hc hp hr hs
    have hb := count_le F p r
    exact pack_lt (show F.card - count F p r < F.card - count F p s by omega)
      (offset_bound p r).le
  · intro r hr p hp q hq
    exact pack_lt (h.advantage hc hr hp hq) (Nat.sub_le n (distance r q))

theorem aligned (h : (profile F).Block A B) : A = B := by
  apply eq_of_subset_of_card_le _ h.2.1.ge
  intro i hi
  by_contra hn
  obtain ⟨j,hj⟩ := card_pos.mp (h.2.1 ▸ card_pos.mpr h.1)
  have hne : i ≠ j := by intro he; exact hn (he.symm ▸ hj)
  exact not_le_of_gt (ask_self F hne) (h.2.2.1 i hi j hj i hn).le

/-- For a cut of C, some i in A sees an outsider j before every member
of A in the strictly positive cyclic order. -/
private theorem crossing (ha : A.Nonempty) (hx : (C \ A).Nonempty) :
    ∃ i ∈ A, ∃ j ∈ C \ A, ∀ p ∈ A, distance i j < distance i p := by
  obtain ⟨i0,hi0⟩ := ha
  obtain ⟨j0,hj0⟩ := hx
  obtain ⟨⟨i,j⟩, hij, hmin⟩ := exists_min_image (A ×ˢ (C \ A))
    (fun z => distance z.1 z.2) ⟨(i0,j0),mem_product.mpr ⟨hi0,hj0⟩⟩
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  refine ⟨i,hi,j,hj,?_⟩
  intro p hp
  have he : distance i j ≤ distance p j := hmin (p,j) (mem_product.mpr ⟨hp,hj⟩)
  have hn : i.val ≠ j.val := fun h => (mem_sdiff.mp hj).2 (Fin.ext h ▸ hi)
  have hpj : p.val ≠ j.val := fun h => (mem_sdiff.mp hj).2 (Fin.ext h ▸ hp)
  unfold distance at he ⊢
  split_ifs at he ⊢ <;> omega

/-- If C is the smallest cluster containing A, every i in A has a
partner p in A sharing no proper subcluster of C with it. -/
private theorem Tree.partner (h : Tree F) (hc : C ∈ F) (ha : A ⊆ C)
    (hmin : ∀ D ∈ F, A ⊆ D → C.card ≤ D.card) (hi : i ∈ A) :
    ∃ p ∈ A, ∀ j ∈ C, count F i p ≤ count F i j := by
  let G := F.filter fun D => i ∈ D ∧ D.card < C.card
  have hex : ∃ p ∈ A, ∀ D ∈ G, p ∉ D := by
    by_cases hn : G.Nonempty
    · obtain ⟨B,hb,hmax⟩ := exists_max_image G card hn
      obtain ⟨hbf,hib,hbc⟩ := mem_filter.mp hb
      have hns : ¬ A ⊆ B := fun he => not_le_of_gt hbc (hmin B hbf he)
      obtain ⟨p,hp,hpb⟩ := not_subset.mp hns
      refine ⟨p,hp,?_⟩
      intro D hd hpd
      obtain ⟨hdf,hid,_⟩ := mem_filter.mp hd
      rcases h.nested B hbf D hdf i hib hid with hbd | hdb
      · exact hpb ((eq_of_subset_of_card_le hbd (hmax _ hd)).symm ▸ hpd)
      · exact hpb (hdb hpd)
    · exact ⟨i,hi,fun D hd => False.elim (hn ⟨D,hd⟩)⟩
  obtain ⟨p,hp,hout⟩ := hex
  refine ⟨p,hp,?_⟩
  intro j hj
  apply card_le_card
  intro Y hy
  obtain ⟨hyf,hiy,hpy⟩ := mem_filter.mp hy
  have hsize : C.card ≤ Y.card :=
    le_of_not_gt (fun hn => hout Y (mem_filter.mpr ⟨hyf,hiy,hn⟩) hpy)
  refine mem_filter.mpr ⟨hyf,hiy,?_⟩
  rcases h.nested C hc Y hyf i (ha hi) hiy with hcy | hyc
  · exact hcy hj
  · exact (eq_of_subset_of_card_le hyc hsize).symm ▸ hj

theorem Tree.no_extra (h : Tree F) (hb : (profile F).Block A A) : A ∈ F := by
  let G := F.filter fun C => A ⊆ C
  have hr : univ ∈ G := mem_filter.mpr ⟨h.root, subset_univ _⟩
  obtain ⟨C,hc,hmin⟩ := exists_min_image G card ⟨_,hr⟩
  obtain ⟨hcf,hac⟩ := mem_filter.mp hc
  by_cases he : C ⊆ A
  · exact (Subset.antisymm he hac) ▸ hcf
  obtain ⟨x,hxc,hxa⟩ := not_subset.mp he
  obtain ⟨i, hi, j, hj, hdist⟩ := crossing hb.1 ⟨x, mem_sdiff.mpr ⟨hxc,hxa⟩⟩
  obtain ⟨p, hp, hlow⟩ := h.partner hcf hac
    (fun D hd hsub => hmin D (mem_filter.mpr ⟨hd,hsub⟩)) hi
  have hscore := Nat.mul_le_mul_right (n+1) (hlow j (mem_sdiff.mp hj).1)
  have hlt := hdist p hp
  have hbd := distance_bound i p
  have hrev := hb.2.2.2 i hi p hp j (mem_sdiff.mp hj).2
  change count F i j * (n+1) + (n-distance i j) <
    count F i p * (n+1) + (n-distance i p) at hrev
  omega

/-- Exact labelled realization. Every input block of the constructed
instance is a prescribed diagonal pair, and all prescribed pairs occur. -/
theorem realization (h : Tree F) :
    ∃ I : Market n, ∀ A B, I.Block A B ↔ A = B ∧ A ∈ F := by
  refine ⟨profile F, ?_⟩
  intro A B
  constructor
  · intro hb
    have := aligned hb
    subst B
    exact ⟨rfl,h.no_extra hb⟩
  · rintro ⟨rfl,ha⟩
    exact h.block ha

/-- A receiver in no proper cluster strictly prefers every other label
to its own. This is the self-last part of the tie-breaking convention. -/
theorem uncovered (F : Family n)
    (hi : ∀ C ∈ F, i ∈ C → C = univ) (hne : j ≠ i) :
    (profile F).keep (i,i) < (profile F).keep (j,i) := by
  have heq : count F i i = count F i j := by
    unfold count
    congr 1
    ext C
    constructor
    · intro hc
      obtain ⟨hf,ha,_⟩ := mem_filter.mp hc
      have hj : j ∈ C := by rw [hi C hf ha]; exact mem_univ _
      exact mem_filter.mpr ⟨hf,ha,hj⟩
    · intro hc
      obtain ⟨hf,ha,_⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hf,ha,ha⟩
  have hd : distance i i = n := by simp [distance]
  have hlt : distance i j < n := by
    have hh : j.val ≠ i.val := fun h => hne (Fin.ext h)
    unfold distance
    split <;> omega
  change count F i i * (n+1) + (n-distance i i) <
    count F i j * (n+1) + (n-distance i j)
  rw [heq,hd]
  omega

end StableMatching.Forest
