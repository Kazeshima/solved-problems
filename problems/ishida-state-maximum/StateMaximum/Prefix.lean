import StateMaximum.Counting

/-!
Arbitrary initial list lengths. An inactive proposer is either held
or at its cap. Fixing this set again produces a complete grid. This
covers the three-receiver computations, where every list has length 3.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {X Y : History n}
  {K S : Finset (Agent n)} {B c : Agent n → ℕ} {p : Agent n}

/-- Reachability with the row caps B. -/
def PrefixRun (B : Agent n → ℕ) (X : History n) : Prop :=
  I.Reach X ∧ ∀ p, pointers X p ≤ B p

/-- Held proposers together with all proposers that hit their caps. -/
def inactive (B : Agent n → ℕ) (X : History n) :=
  I.holders X ∪ univ.filter (fun p => pointers X p = B p)

def cappedRun (B : Agent n → ℕ) (S : Finset (Agent n)) : History n :=
  (I.stopped_exists ∅ (fun p => if p ∈ S then B p else 0)).choose

def cappedTrials (B : Agent n → ℕ) (S : Finset (Agent n)) : Agent n → ℕ :=
  pointers (I.cappedRun B S)

theorem capped_stop (B : Agent n → ℕ) (S : Finset (Agent n)) :
    I.Stopped ∅ (fun p => if p ∈ S then B p else 0) (I.cappedRun B S) :=
  (I.stopped_exists ∅ (fun p => if p ∈ S then B p else 0)).choose_spec

theorem capped_le (B : Agent n → ℕ) (S : Finset (Agent n)) (p : Agent n) :
    I.cappedTrials B S p ≤ B p := by
  have h := (I.capped_stop B S).bound p (by simp)
  exact le_trans h (by split <;> simp)

theorem mem_inactive : p ∈ I.inactive B X ↔
    p ∈ I.holders X ∨ pointers X p = B p := by
  simp [inactive]

variable {I}

theorem PrefixRun.active_lt (hx : I.PrefixRun B X)
    (hh : I.inactive B X = K) (hp : p ∉ K) :
    pointers X p < I.cappedTrials B (insert p K) p := by
  have hn : p ∉ I.inactive B X := by rwa [hh]
  obtain ⟨hf,hne⟩ := not_or.mp (mt I.mem_inactive.mpr hn)
  have hlt : pointers X p < B p := lt_of_le_of_ne (hx.2 p) hne
  let c : Agent n → ℕ := fun a => if a = p then pointers X p else 0
  have hc : ∀ a, a ∉ I.holders X → c a ≤ pointers X a := by
    intro a _
    by_cases h : a = p <;> simp [c,h]
  obtain ⟨Y,hy,sub,hhy,fy⟩ := hx.1.lower rfl hc
  obtain ⟨e,he,hn,hr⟩ := hy.enable (show p ∉ I.holders Y by rwa [hhy])
  have hs : insert e Y ⊆ I.cappedRun B (insert p K) := by
    apply (I.capped_stop _ _).contains (.step hy hn hr)
    intro a _
    rw [pointers_step hn,he]
    by_cases h : a = p
    · subst a
      simpa [fy p hf,c] using hlt
    · have hpa : p ≠ a := Ne.symm h
      by_cases ha : a ∈ K
      · simpa [ha,hpa] using le_trans (pointers_mono sub a) (hx.2 a)
      · have hv : a ∉ I.holders X := fun hax => ha (hh ▸ I.mem_inactive.mpr (.inl hax))
        simp [fy a hv,c,h,hpa,ha]
  have h := pointers_mono hs p
  rw [pointers_step hn,fy p hf] at h
  simpa [he,c,cappedTrials,Nat.lt_iff_add_one_le] using h

/-- Restrict to a set S of inactive proposers. Their capped run
cannot leave the given prefix. -/
theorem PrefixRun.capped_subset (hx : I.PrefixRun B X)
    (hs : S ⊆ I.inactive B X) : I.cappedRun B S ⊆ X := by
  have hy := I.capped_stop B S
  by_contra hn
  obtain ⟨e,he,hn,hr⟩ := hy.reach.missing hn
  have hlt := hx.1.missing_lt hy.reach hn he
  have hb := hy.bound e.1 (by simp)
  by_cases hp : e.1 ∈ S
  · rcases I.mem_inactive.mp (hs hp) with hf | hv
    · obtain ⟨f,hf,hfe⟩ := mem_image.mp hf
      exact ((hx.1.ready_iff hn).mp hr).2 f hf hfe
    · rw [if_pos hp] at hb
      exact (not_lt_of_ge (le_trans hb hv.ge)) hlt
  · rw [if_neg hp] at hb
    omega

theorem prefix_exists (I : Market n)
    (hc : ∀ p, p ∉ K → c p < I.cappedTrials B (insert p K) p) :
    ∃ X, I.PrefixRun B X ∧ I.inactive B X = K ∧ ∀ p, p ∉ K → pointers X p = c p := by
  obtain ⟨X,hx⟩ := I.stopped_exists ∅ (fun p => if p ∈ K then B p else c p)
  have hpr : I.PrefixRun B X := by
    refine ⟨hx.reach,?_⟩
    intro p
    apply le_trans (hx.bound p (by simp))
    split
    · exact le_rfl
    · rename_i hn
      exact le_trans (hc p hn).le (I.capped_le _ _ _)
  have hs : K ⊆ I.inactive B X := by
    intro p hp
    apply I.mem_inactive.mpr
    by_cases h : p ∈ I.holders X
    · exact .inl h
    · exact .inr (by simpa [hp] using hx.filled h)
  have ht : I.inactive B X ⊆ K := by
    intro p hp
    by_contra hn
    have sub := hpr.capped_subset (insert_subset hp hs)
    have h := hx.bound p (by simp)
    rw [if_neg hn] at h
    exact (not_lt_of_ge (le_trans (pointers_mono sub p) h)) (hc p hn)
  refine ⟨X,hpr,Subset.antisymm ht hs,?_⟩
  intro p hp
  have hf : p ∉ I.holders X := fun h => hp (ht (I.mem_inactive.mpr (.inl h)))
  simpa [hp] using hx.filled hf

private theorem prefix_subset (hx : I.PrefixRun B X) (hy : I.PrefixRun B Y)
    (hh : I.inactive B X = K)
    (hc : ∀ p, p ∉ K → pointers Y p ≤ pointers X p) : Y ⊆ X := by
  by_contra hn
  obtain ⟨e,he,hn,hr⟩ := hy.1.missing hn
  have hlt := hx.1.missing_lt hy.1 hn he
  by_cases h : e.1 ∈ K
  · rw [← hh] at h
    rcases I.mem_inactive.mp h with hf | hv
    · obtain ⟨f,hf,hfe⟩ := mem_image.mp hf
      exact ((hx.1.ready_iff hn).mp hr).2 f hf hfe
    · exact (not_lt_of_ge (le_trans (hy.2 _) hv.ge)) hlt
  · exact (not_lt_of_ge (hc _ h)) hlt

theorem PrefixRun.inj (hx : I.PrefixRun B X) (hy : I.PrefixRun B Y)
    (hh : I.inactive B X = K) (hh' : I.inactive B Y = K)
    (hc : ∀ p, p ∉ K → pointers X p = pointers Y p) : X = Y :=
  Subset.antisymm (prefix_subset hy hx hh' (fun p hp => (hc p hp).le))
    (prefix_subset hx hy hh (fun p hp => (hc p hp).ge))

end StableMatching.Market
