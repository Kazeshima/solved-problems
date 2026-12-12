import LastEntry.EndSteps

/-! Bijection of high suffixes by incrementing their letters. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

def raised (s : Word) : Word := s.map Nat.succ

variable {i n k : ℕ} {u s : Word}

theorem raised_bound (s : Word) (k : ℕ) :
    Bound (k+1) (raised s) ↔ Bound k s := by
  induction s generalizing k with
  | nil => rfl
  | cons a s ih =>
    change Bound (k+1) ((a+1)::raised s) ↔ Bound k (a::s)
    rw [Bound,Bound,ih,Nat.succ_le_succ_iff]

theorem raised_good (s : Word) : No120 (raised s) ↔ No120 s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      change No120 ((a+1)::(b+1)::raised s) ↔ No120 (a::b::s)
      rw [No120,No120,Nat.succ_lt_succ_iff]
      apply and_congr _ ih
      simp only [raised,List.mem_map,forall_exists_index,and_imp,
        forall_apply_eq_imp_iff₂,Nat.succ_le_succ_iff]

theorem raised_rmin (s : Word) : rmin (raised s) = rmin s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change rmin ((a+1)::raised s) = _
    rw [rmin,rmin,ih]
    simp only [raised,List.mem_map,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂,Nat.succ_lt_succ_iff]

theorem raised_iff : raised s ∈ upperPart 1 i n ↔ s ∈ upperPart 0 i n := by
  rw [mem_upper,mem_upper,show 1+1+i = 0+1+i+1 by omega,raised_bound,raised_good]
  simp [raised,Above]

theorem raised_inj : Function.Injective raised := by
  intro a b h
  have hh (w : Word) : down (raised w) = w := by
    simp only [down,raised,List.map_map]
    exact List.map_id w
  rw [← hh a,h,hh]

theorem raised_image (i n : ℕ) :
    (upperPart 0 i n).image raised = upperPart 1 i n := by
  ext s
  rw [mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩; exact raised_iff.mpr hw
  · intro hs
    have hh : raised (down s) = s := by
      have ha := (mem_upper.mp hs).2.2.1
      simp only [raised,down,List.map_map]
      rw [List.map_congr_left (g:=id) (by
        intro j hj
        have := ha j hj
        simp [Nat.pred_eq_sub_one]
        omega),List.map_id]
    exact ⟨down s,raised_iff.mp (by rwa [hh]),hh⟩

end LastEntry
