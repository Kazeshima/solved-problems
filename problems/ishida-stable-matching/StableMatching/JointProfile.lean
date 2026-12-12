import StableMatching.Forest
import StableMatching.Visiting

/-!
A spare label s belongs to no proper prescribed block. Starting from the
exact diagonal profile, let proposer s rank its own receiver last. Each
other proposer puts receiver s immediately after the partners sharing a
proper block with it (including its own label). Every receiver moves s
to last place without disturbing the other proposers' relative order.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Forest
variable {n : ℕ} (F : Family n) (s i j : Agent n)

def Spare : Prop := ∀ C ∈ F, s ∈ C → C = univ

def Near : Prop :=
  i = j ∨ ∃ C ∈ F, s ∉ C ∧ i ∈ C ∧ j ∈ C

private def limit :=
  ((univ.image (profile F).ask).max' ⟨_,mem_image_of_mem _ (mem_univ (s,s))⟩) + 1

private theorem below : (profile F).ask (i,j) < limit F s :=
  Nat.lt_succ_of_le (le_max' _ _ (mem_image_of_mem _ (mem_univ _)))

private def score :=
  if i = s then (if j = s then n else j.val)
  else if j = s then limit F s
  else if Near F s i j then (profile F).ask (i,j)
  else limit F s + 1 + j.val

private theorem score_inj (k : Agent n) (he : score F s i j = score F s i k) : j = k := by
  by_cases hi : i = s
  · simp only [score,if_pos hi] at he
    split_ifs at he <;> subst_vars <;> apply Fin.ext <;> omega
  simp only [score,if_neg hi] at he
  have hj := below F s i j
  have hk := below F s i k
  split_ifs at he <;> subst_vars
  all_goals first
    | exact congrArg Prod.snd ((profile F).ask_inj (show (i,j).1 = (i,k).1 from rfl) he)
    | apply Fin.ext; omega

def joint : Market n where
  ask e := score F s e.1 e.2
  keep e := if e.1 = s then 0 else (profile F).keep e + 1
  ask_inj := by
    rintro ⟨a,b⟩ ⟨c,d⟩ (ha : a = c) he
    subst c
    exact Prod.ext rfl (score_inj F s a b d he)
  keep_inj := by
    rintro ⟨a,b⟩ ⟨c,d⟩ (hb : b = d) he
    subst d
    change (if a = s then 0 else (profile F).keep (a,b) + 1) =
      (if c = s then 0 else (profile F).keep (c,b) + 1) at he
    split_ifs at he <;> subst_vars
    all_goals first
      | rfl
      | exact (profile F).keep_inj rfl (Nat.succ.inj he)

variable {F s i j} {k : Agent n} {A B C : Finset (Agent n)}

theorem top (hi : i ≠ s) (hj : j ≠ s) (hne : Near F s i j) :
    (joint F s).ask (i,j) = (profile F).ask (i,j) := by
  change score F s i j = _
  simp only [score,if_neg hi,if_neg hj,if_pos hne]

private theorem far (hi : i ≠ s) (hne : ¬ Near F s i j) :
    limit F s ≤ (joint F s).ask (i,j) := by
  change _ ≤ score F s i j
  simp only [score,if_neg hi,if_neg hne]
  split <;> omega

private theorem before (hi : i ≠ s) (hj : j ≠ s) (hne : Near F s i j)
    (hlt : (profile F).ask (i,j) < (profile F).ask (i,k)) :
    (joint F s).ask (i,j) < (joint F s).ask (i,k) := by
  rw [top hi hj hne]
  by_cases hk : k = s
  · subst k
    change _ < score F s i s
    simp [score,hi]
    exact below F s i j
  by_cases hnear : Near F s i k
  · rwa [top hi hk hnear]
  exact (below F s i j).trans_le (far hi hnear)

theorem ordinary_keep (F : Family n) (i : Agent n) (hj : j ≠ s) :
    (joint F s).keep (j,i) = (profile F).keep (j,i)+1 := if_neg hj

private theorem spare_keep (F : Family n) (s i : Agent n) :
    (joint F s).keep (s,i) = 0 := if_pos rfl

theorem joint_visits (F : Family n) (s : Agent n) : (joint F s).Visiting s where
  start i hi j hj := before hi hi (.inl rfl) (ask_self F (Ne.symm hj))
  last i hi := by
    change score F s s i < score F s s s
    simp only [score,if_pos rfl,if_neg hi]
    exact i.isLt
  beats i hi := by
    rw [spare_keep,ordinary_keep F i hi]
    exact Nat.succ_pos _

theorem joint_block (h : Tree F) (hs : Spare F s) (hc : C ∈ F) :
    (joint F s).Block C C := by
  by_cases hfull : C = univ
  · subst C
    exact ⟨h.nonempty _ hc,rfl,fun _ _ _ _ _ hn => False.elim (hn (mem_univ _)),
      fun _ _ _ _ _ hn => False.elim (hn (mem_univ _))⟩
  have hn : s ∉ C := fun hx => hfull (hs C hc hx)
  have he : ∀ i ∈ C, i ≠ s := fun i hi heq => hn (heq ▸ hi)
  have hb := h.block hc
  refine ⟨hb.1,rfl,?_,?_⟩
  · intro p hp r hr k hk
    exact before (he p hp) (he r hr) (.inr ⟨C,hc,hn,hp,hr⟩) (hb.2.2.1 p hp r hr k hk)
  · intro r hr p hp q hq
    rw [ordinary_keep F r (he p hp)]
    by_cases hqs : q = s
    · subst q
      rw [spare_keep]
      exact Nat.succ_pos _
    rw [ordinary_keep F r hqs]
    exact Nat.succ_lt_succ (hb.2.2.2 r hr p hp q hq)

theorem joint_aligned (hb : (joint F s).Block A B) :
    A = B ∧ (s ∈ A → A = univ) := by
  have hv := joint_visits F s
  by_cases ha : s ∈ A
  · have hs : s ∈ B := by
      by_contra hn
      have sub : B ⊆ A := by
        intro j hj
        by_contra hjn
        have hjs : j ≠ s := fun h => hn (h ▸ hj)
        exact not_le_of_gt (hv.beats j hjs) (hb.2.2.2 j hj s ha j hjn).le
      exact hn (eq_of_subset_of_card_le sub hb.2.1.le ▸ ha)
    have hfull : B = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra hi
      have hne : i ≠ s := fun h => hi (h.symm ▸ hs)
      exact not_le_of_gt (hv.last i hne) (hb.2.2.1 s ha s hs i hi).le
    have hab : A = B := eq_of_subset_of_card_le (by rw [hfull]; exact subset_univ _) hb.2.1.ge
    exact ⟨hab,fun _ => hab.trans hfull⟩
  refine ⟨eq_of_subset_of_card_le ?_ hb.2.1.ge,fun h => False.elim (ha h)⟩
  intro i hi
  by_contra hn
  obtain ⟨j,hj⟩ := card_pos.mp (hb.2.1 ▸ card_pos.mpr hb.1)
  have his : i ≠ s := fun h => ha (h ▸ hi)
  have hji : j ≠ i := fun h => hn (h ▸ hj)
  exact not_le_of_gt (hv.start i his j hji) (hb.2.2.1 i hi j hj i hn).le


theorem joint_near (hb : (joint F s).Block A A)
    (hs : s ∉ A) (hi : i ∈ A) (hj : j ∈ A) : Near F s i j := by
  have his : i ≠ s := fun h => hs (h ▸ hi)
  by_contra hn
  have hh := hb.2.2.1 i hi j hj s hs
  have hlim : (joint F s).ask (i,s) = limit F s := by
    change score F s i s = _
    simp [score,his]
  rw [hlim] at hh
  exact not_le_of_gt hh (far his hn)

end StableMatching.Forest
